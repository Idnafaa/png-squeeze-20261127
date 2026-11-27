// deflate.mjs — an optimal-parse DEFLATE compressor written from RFC 1951.
//
// Pipeline per block: a quick greedy parse gathers symbol frequencies; a
// length-limited Huffman code (package-merge) turns those frequencies into
// bit costs; a shortest-path dynamic program over the block then finds the
// cheapest token stream under that cost model (hash-chain match finder);
// blocks that exhaust the caller's deterministic work budget fall back to a
// lazy-matching parse. Each block is emitted with dynamic Huffman tables
// rebuilt from its own final token frequencies, or as a stored block when
// that is smaller. The result is wrapped as a zlib stream (RFC 1950).
//
// No clocks, no randomness: the budget is counted in input positions.

const MIN_MATCH = 3;
const MAX_MATCH = 258;
const BLOCK = 262144;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;

// length codes 257..285: base length and extra bits per code index 0..28
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// distance codes 0..29: base distance and extra bits
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// per length value 3..258: code index and extra bits
const LEN_CODE = new Int32Array(MAX_MATCH + 1);
const LEN_EB = new Int32Array(MAX_MATCH + 1);
for (let c = 0; c < 29; c++) {
  const lo = LEN_BASE[c];
  const hi = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
  for (let l = lo; l <= hi && l <= MAX_MATCH; l++) { LEN_CODE[l] = c; LEN_EB[l] = LEN_EXTRA[c]; }
}
const DIST_CODE = new Int32Array(32769);
const DIST_EB = new Int32Array(32769);
for (let c = 0; c < 30; c++) {
  const lo = DIST_BASE[c];
  const hi = c === 29 ? 32768 : DIST_BASE[c + 1] - 1;
  for (let d = lo; d <= hi; d++) { DIST_CODE[d] = c; DIST_EB[d] = DIST_EXTRA[c]; }
}

function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length; i++) {
    a += data[i];
    if (a >= 65521) a -= 65521;
    b += a;
    if (b >= 0x80000000) b %= 65521;
  }
  b %= 65521;
  return ((b << 16) | a) >>> 0;
}

// ------------------------------------------------- length-limited Huffman
// Package-merge: optimal code lengths with no length above maxLen.
function limitedLengths(freq, maxLen) {
  const n = freq.length;
  const lengths = new Int32Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  syms.sort((a, b) => freq[a] - freq[b] || a - b);
  const leaves = syms.map((s) => {
    const cnt = new Int32Array(n);
    cnt[s] = 1;
    return { w: freq[s], cnt };
  });
  let list = leaves;
  for (let level = 1; level < maxLen; level++) {
    const packs = [];
    for (let i = 0; i + 1 < list.length; i += 2) {
      const a = list[i], bb = list[i + 1];
      const cnt = new Int32Array(n);
      for (let s = 0; s < n; s++) cnt[s] = a.cnt[s] + bb.cnt[s];
      packs.push({ w: a.w + bb.w, cnt });
    }
    const merged = [];
    let li = 0, pi = 0;
    while (li < leaves.length || pi < packs.length) {
      if (pi >= packs.length || (li < leaves.length && leaves[li].w <= packs[pi].w)) merged.push(leaves[li++]);
      else merged.push(packs[pi++]);
    }
    list = merged;
  }
  const need = 2 * syms.length - 2;
  const total = new Int32Array(n);
  const take = Math.min(need, list.length);
  for (let i = 0; i < take; i++) {
    const cnt = list[i].cnt;
    for (let s = 0; s < n; s++) total[s] += cnt[s];
  }
  for (const s of syms) lengths[s] = total[s] > 0 ? total[s] : maxLen;
  return lengths;
}

// canonical codes from lengths; returns {codes, rev} per symbol
function canonical(lengths) {
  const maxLen = 15;
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < lengths.length; i++) if (lengths[i]) blCount[lengths[i]]++;
  const next = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    next[bits] = code;
  }
  const codes = new Int32Array(lengths.length);
  const rev = new Int32Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (!l) continue;
    const c = next[l]++;
    codes[s] = c;
    let r = 0, x = c;
    for (let k = 0; k < l; k++) { r = (r << 1) | (x & 1); x >>= 1; }
    rev[s] = r;
  }
  return { codes, rev };
}

// ------------------------------------------------------------ bit writer
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  bits(value, count) {
    this.acc |= value << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 255);
      this.acc >>= 8;
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) {
      this.bytes.push(this.acc & 255);
      this.acc = 0; this.nbits = 0;
    }
  }
  raw(bytes) { for (let i = 0; i < bytes.length; i++) this.bytes.push(bytes[i]); }
  finish() { this.align(); return Uint8Array.from(this.bytes); }
}

// ---------------------------------------------------------- match finder
// Chains over one block (plus up to 32 KiB of look-back before it).
class Matcher {
  constructor(data, lo, end, shared) {
    this.data = data;
    this.head = new Int32Array(HASH_SIZE).fill(-1);
    this.prev = shared.prev;
    this.headAt = shared.headAt;
    const stop = Math.min(end, data.length - 2);
    for (let p = lo; p < stop; p++) {
      const h = this.hash(p);
      this.headAt[p] = this.head[h];
      this.prev[p] = this.head[h];
      this.head[h] = p;
    }
  }
  hash(p) {
    const d = this.data;
    const v = (d[p] << 16) ^ (d[p + 1] << 8) ^ d[p + 2];
    return Math.imul(v, 0x9e3779b1) >>> (32 - HASH_BITS);
  }
  matchLen(p, i, maxL) {
    const d = this.data;
    let l = 0;
    if (((p - i) & 3) === 0 && maxL >= 4) {
      // word-at-a-time path when both pointers share alignment
      while (l + 4 <= maxL && d[p + l] === d[i + l] && d[p + l + 1] === d[i + l + 1] &&
             d[p + l + 2] === d[i + l + 2] && d[p + l + 3] === d[i + l + 3]) l += 4;
    }
    while (l < maxL && d[p + l] === d[i + l]) l++;
    return l;
  }
  // longest match at i; returns [len, dist]
  longest(i, end, maxChain) {
    const maxL = Math.min(MAX_MATCH, end - i);
    if (maxL < MIN_MATCH) return [0, 0];
    let bestLen = 0, bestDist = 0;
    let p = this.headAt[i];
    let steps = maxChain;
    while (p >= 0 && steps-- > 0) {
      const dist = i - p;
      if (dist > 32768) break;
      if (bestLen === 0 || this.data[p + bestLen] === this.data[i + bestLen]) {
        const l = this.matchLen(p, i, maxL);
        if (l >= MIN_MATCH && l > bestLen) {
          bestLen = l; bestDist = dist;
          if (l >= maxL || l >= 128) break;
        }
      }
      p = this.prev[p];
    }
    return [bestLen, bestDist];
  }
}

// --------------------------------------------------------------- parsing
// Tokens: parallel arrays kind (0 literal, 1 match), a (byte or length),
// b (distance). Returned as one object with count.
function newTokens(cap) {
  return { kind: new Uint8Array(cap), a: new Uint16Array(cap), b: new Uint16Array(cap), n: 0 };
}
function pushTok(t, kind, a, b) {
  t.kind[t.n] = kind; t.a[t.n] = a; t.b[t.n] = b; t.n++;
}
function greedyParse(data, m, start, end, maxChain) {
  const t = newTokens(end - start + 1);
  let i = start;
  while (i < end) {
    const [len, dist] = i + 2 < end ? m.longest(i, end, maxChain) : [0, 0];
    if (len >= MIN_MATCH) { pushTok(t, 1, len, dist); i += len; }
    else { pushTok(t, 0, data[i], 0); i++; }
  }
  return t;
}
function lazyParse(data, m, start, end, maxChain) {
  const t = newTokens(end - start + 1);
  let i = start;
  while (i < end) {
    const [len, dist] = i + 2 < end ? m.longest(i, end, maxChain) : [0, 0];
    if (len >= MIN_MATCH) {
      if (i + 1 < end) {
        const [len2] = i + 3 < end ? m.longest(i + 1, end, maxChain) : [0, 0];
        if (len2 > len) { pushTok(t, 0, data[i], 0); i++; continue; }
      }
      pushTok(t, 1, len, dist); i += len;
    } else { pushTok(t, 0, data[i], 0); i++; }
  }
  return t;
}
// Shortest-path parse under a bit-cost model.
function dpParse(data, m, start, end, litCost, lenCost, distCost, maxChain) {
  const n = end - start;
  const dp = new Float64Array(n + 1).fill(Infinity);
  const pred = new Int32Array(n + 1).fill(-1);
  const tlen = new Int32Array(n + 1);
  const tdist = new Int32Array(n + 1);
  dp[0] = 0;
  for (let ii = 0; ii < n; ii++) {
    const base = dp[ii];
    if (base === Infinity) continue;
    const i = start + ii;
    // literal
    const lc = base + litCost[data[i]];
    if (lc < dp[ii + 1]) { dp[ii + 1] = lc; pred[ii + 1] = ii; tlen[ii + 1] = 0; }
    if (ii + MIN_MATCH > n || i + 2 >= end) continue;
    const maxL = Math.min(MAX_MATCH, n - ii);
    let p = m.headAt[i];
    let steps = maxChain;
    let bestLen = 0;
    while (p >= 0 && steps-- > 0) {
      const dist = i - p;
      if (dist > 32768) break;
      if (bestLen === 0 || data[p + bestLen] === data[i + bestLen]) {
        const l = m.matchLen(p, i, maxL);
        if (l >= MIN_MATCH) {
          const dc = distCost[dist];
          for (let L = l; L >= MIN_MATCH; L--) {
            const c = base + lenCost[L] + dc;
            if (c < dp[ii + L]) { dp[ii + L] = c; pred[ii + L] = ii; tlen[ii + L] = L; tdist[ii + L] = dist; }
            if (L !== l && L > 4) { /* only longest and short lengths */ 
              if (L === 5) L = 4; // jump: try l, then 4, then 3
            }
            if (L === MIN_MATCH) break;
            if (L === l && l > 5) L = 6; // next iteration L becomes 5 -> adjusted to 4 above
          }
          if (l > bestLen) { bestLen = l; if (l >= maxL || l >= 128) break; }
        }
      }
      p = m.prev[p];
    }
  }
  // walk back
  const rev = [];
  let pos = n;
  while (pos > 0) {
    const pr = pred[pos];
    if (pr < 0) break; // cannot happen on a connected parse
    if (tlen[pos] === 0) rev.push([0, data[start + pr], 0]);
    else rev.push([1, tlen[pos], tdist[pos]]);
    pos = pr;
  }
  rev.reverse();
  const t = newTokens(rev.length);
  for (const [k, a, b] of rev) pushTok(t, k, a, b);
  return t;
}

// -------------------------------------------------------------- encoding
function tokenFreqs(t) {
  const lit = new Int32Array(286);
  const dist = new Int32Array(30);
  for (let i = 0; i < t.n; i++) {
    if (t.kind[i] === 0) lit[t.a[i]]++;
    else { lit[257 + LEN_CODE[t.a[i]]]++; dist[DIST_CODE[t.b[i]]]++; }
  }
  lit[256] = 1;
  return { lit, dist };
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function encodeBlock(bw, data, start, end, t, isFinal) {
  const { lit, dist } = tokenFreqs(t);
  const litLen = limitedLengths(lit, 15);
  const distLen = limitedLengths(dist, 15);
  // guarantee decodable tables: at least two codes in each alphabet
  const ensureTwo = (lengths) => {
    let count = 0, first = -1;
    for (let i = 0; i < lengths.length; i++) if (lengths[i]) { count++; if (first < 0) first = i; }
    if (count === 1) { lengths[first === 0 ? 1 : 0] = 1; }
    if (count === 0) { lengths[0] = 1; lengths[1] = 1; }
  };
  ensureTwo(litLen);
  ensureTwo(distLen);
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  // run-length encode the code-length sequence
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const rle = []; // [symbol, extraValue, extraBits]
  const clFreq = new Int32Array(19);
  const emit = (sym, ev, eb) => { rle.push([sym, ev, eb]); clFreq[sym]++; };
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    if (v === 0) {
      let run = 1;
      while (i + run < seq.length && seq[i + run] === 0) run++;
      i += run;
      while (run >= 11) { const take = Math.min(run, 138); emit(18, take - 11, 7); run -= take; }
      if (run >= 3) { emit(17, run - 3, 3); run = 0; }
      while (run-- > 0) emit(0, 0, 0);
    } else {
      emit(v, 0, 0);
      i++;
      let run = 0;
      while (i + run < seq.length && seq[i + run] === v) run++;
      i += run;
      while (run >= 3) { const take = Math.min(run, 6); emit(16, take - 3, 2); run -= take; }
      while (run-- > 0) emit(v, 0, 0);
    }
  }
  const clLen = limitedLengths(clFreq, 7);
  {
    let count = 0, first = -1;
    for (let s = 0; s < 19; s++) if (clLen[s]) { count++; if (first < 0) first = s; }
    if (count === 1) clLen[first === 0 ? 1 : 0] = 1;
    if (count === 0) { clLen[0] = 1; clLen[1] = 1; }
  }
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  // estimate dynamic size vs stored size before writing
  const litC = canonical(litLen), distC = canonical(distLen), clC = canonical(clLen);
  let estBits = 3 + 5 + 5 + 4 + hclen * 3;
  for (const [sym, , eb] of rle) estBits += clLen[sym] + eb;
  for (let k = 0; k < t.n; k++) {
    if (t.kind[k] === 0) estBits += litLen[t.a[k]];
    else {
      const lc = LEN_CODE[t.a[k]];
      estBits += litLen[257 + lc] + LEN_EXTRA[lc] + distLen[DIST_CODE[t.b[k]]] + DIST_EXTRA[DIST_CODE[t.b[k]]];
    }
  }
  estBits += litLen[256];
  const storedBits = 3 + 32 + (end - start) * 8 + 7; // header + LEN/NLEN + payload + slack
  bw.bits(isFinal ? 1 : 0, 1);
  if (estBits >= storedBits) {
    bw.bits(0, 2);
    bw.align();
    const len = end - start;
    bw.raw([len & 255, (len >> 8) & 255, (~len) & 255, ((~len) >> 8) & 255]);
    bw.raw(data.subarray(start, end));
    return;
  }
  bw.bits(2, 2);
  bw.bits(hlit - 257, 5);
  bw.bits(hdist - 1, 5);
  bw.bits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.bits(clLen[CL_ORDER[k]], 3);
  for (const [sym, ev, eb] of rle) {
    bw.bits(clC.rev[sym], clLen[sym]);
    if (eb) bw.bits(ev, eb);
  }
  for (let k = 0; k < t.n; k++) {
    if (t.kind[k] === 0) {
      bw.bits(litC.rev[t.a[k]], litLen[t.a[k]]);
    } else {
      const len = t.a[k], dcode = DIST_CODE[t.b[k]];
      const lc = LEN_CODE[len];
      bw.bits(litC.rev[257 + lc], litLen[257 + lc]);
      if (LEN_EXTRA[lc]) bw.bits(len - LEN_BASE[lc], LEN_EXTRA[lc]);
      bw.bits(distC.rev[dcode], distLen[dcode]);
      if (DIST_EXTRA[dcode]) bw.bits(t.b[k] - DIST_BASE[dcode], DIST_EXTRA[dcode]);
    }
  }
  bw.bits(litC.rev[256], litLen[256]);
}

// -------------------------------------------------------------- top level
// Compress `data` (a filtered PNG stream) as a zlib stream. dpBudget is the
// number of positions that may receive the full optimal-parse treatment,
// counted deterministically from the input.
export function optDeflate(data, dpBudget) {
  const n = data.length;
  const bw = new BitWriter();
  if (n === 0) {
    bw.bits(1, 1); bw.bits(0, 2); bw.align();
    bw.raw([0, 0, 255, 255]);
  } else {
    const shared = { prev: new Int32Array(n).fill(-1), headAt: new Int32Array(n).fill(-1) };
    let start = 0;
    while (start < n) {
      const end = Math.min(start + BLOCK, n);
      const isFinal = end === n;
      const lo = Math.max(0, start - 32768);
      const m = new Matcher(data, lo, end, shared);
      // cost model from a greedy first pass
      const probe = greedyParse(data, m, start, end, 128);
      const { lit, dist } = tokenFreqs(probe);
      const litLen = limitedLengths(lit, 15);
      const distLen = limitedLengths(dist, 15);
      const litCost = new Float64Array(286);
      for (let s = 0; s < 286; s++) litCost[s] = litLen[s] > 0 ? litLen[s] : 13;
      const lenCost = new Float64Array(MAX_MATCH + 1);
      for (let l = MIN_MATCH; l <= MAX_MATCH; l++) {
        const lc = LEN_CODE[l];
        lenCost[l] = (litLen[257 + lc] > 0 ? litLen[257 + lc] : 13) + LEN_EXTRA[lc];
      }
      const distCost = new Float64Array(32769);
      for (let d = 1; d <= 32768; d++) {
        const dc = DIST_CODE[d];
        distCost[d] = (distLen[dc] > 0 ? distLen[dc] : 8) + DIST_EXTRA[dc];
      }
      let tokens;
      if (end - start <= dpBudget) {
        tokens = dpParse(data, m, start, end, litCost, lenCost, distCost, 256);
        dpBudget -= end - start;
      } else {
        tokens = lazyParse(data, m, start, end, 256);
      }
      encodeBlock(bw, data, start, end, tokens, isFinal);
      start = end;
    }
  }
  const body = bw.finish();
  const out = new Uint8Array(body.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  const ad = adler32(data);
  out[body.length + 2] = (ad >>> 24) & 255;
  out[body.length + 3] = (ad >>> 16) & 255;
  out[body.length + 4] = (ad >>> 8) & 255;
  out[body.length + 5] = ad & 255;
  return out;
}
