// squeeze-png: a lossless PNG re-encoder written from the PNG and DEFLATE
// specifications. It reads each screenshot under MAKEFUN_INPUT_DIR, studies
// its pixels, tries several legal PNG shapes (palette, grey, RGB, grey+alpha,
// RGBA, tRNS keying), filters every shape several ways, deflates the most
// promising candidates with zlib level 9, then tries to shave the winner
// further with its own optimal-parse deflate (deflate.mjs). The smallest
// exact encoding wins. Deterministic: every budget below is derived from
// input sizes only, never from a clock.
//
// Run:  MAKEFUN_INPUT_DIR=/input MAKEFUN_OUTPUT_DIR=/output node main.ts

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants as ZC } from 'node:zlib';
import { optDeflate } from './deflate.mjs';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------- CRC-32
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ------------------------------------------------------------- PNG output
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function chunk(type, data) {
  const out = new Uint8Array(data.length + 12);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function buildPng(w, h, colourType, plte, trns, idat) {
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, w);
  dv.setUint32(4, h);
  ihdr[8] = 8; // bit depth
  ihdr[9] = colourType;
  const parts = [SIG, chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat), chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
// Fixed per-file overhead of a PNG with the given extra chunks, used when
// comparing candidates whose IDAT streams are already known.
function pngOverhead(plte, trns) {
  return 8 + 25 + 12 + 12 + (plte ? plte.length + 12 : 0) + (trns ? trns.length + 12 : 0);
}

// ------------------------------------------------------------- PNG input
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
// Decode a PNG of bit depth 8 (any accepted colour type) to RGBA pixels.
function decodeInput(bytes) {
  let pos = 8;
  let w = 0, h = 0, type = 6;
  let plte = null, trns = null;
  const idat = [];
  while (pos + 8 <= bytes.length) {
    const len = new DataView(bytes.buffer, bytes.byteOffset + pos).getUint32(0);
    const name = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (name === 'IHDR') {
      const dv = new DataView(bytes.buffer, bytes.byteOffset + pos + 8);
      w = dv.getUint32(0); h = dv.getUint32(4); type = data[9];
    } else if (name === 'PLTE') plte = data;
    else if (name === 'tRNS') trns = data;
    else if (name === 'IDAT') idat.push(data);
    else if (name === 'IEND') break;
    pos += 12 + len;
  }
  let rawLen = 0;
  for (const d of idat) rawLen += d.length;
  const joined = new Uint8Array(rawLen);
  { let o = 0; for (const d of idat) { joined.set(d, o); o += d.length; } }
  const raw = inflateSync(joined);
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[type];
  const stride = w * ch;
  const samples = new Uint8Array(stride * h);
  let rp = 0;
  for (let y = 0; y < h; y++) {
    const f = raw[rp++];
    const rowOff = y * stride;
    const upOff = rowOff - stride;
    for (let x = 0; x < stride; x++) {
      const v = raw[rp++];
      const a = x >= ch ? samples[rowOff + x - ch] : 0;
      const b = y > 0 ? samples[upOff + x] : 0;
      const c = x >= ch && y > 0 ? samples[upOff + x - ch] : 0;
      let r;
      switch (f) {
        case 0: r = v; break;
        case 1: r = (v + a) & 255; break;
        case 2: r = (v + b) & 255; break;
        case 3: r = (v + ((a + b) >> 1)) & 255; break;
        default: r = (v + paeth(a, b, c)) & 255;
      }
      samples[rowOff + x] = r;
    }
  }
  const rgba = new Uint8Array(w * h * 4);
  if (type === 6) rgba.set(samples);
  else if (type === 4) {
    for (let i = 0, j = 0; i < samples.length; i += 2, j += 4) {
      rgba[j] = rgba[j + 1] = rgba[j + 2] = samples[i]; rgba[j + 3] = samples[i + 1];
    }
  } else if (type === 2) {
    const tg = trns && trns.length >= 6
      ? [trns[1], trns[3], trns[5]] : null;
    for (let i = 0, j = 0; i < samples.length; i += 3, j += 4) {
      rgba[j] = samples[i]; rgba[j + 1] = samples[i + 1]; rgba[j + 2] = samples[i + 2];
      rgba[j + 3] = tg && samples[i] === tg[0] && samples[i + 1] === tg[1] && samples[i + 2] === tg[2] ? 0 : 255;
    }
  } else if (type === 0) {
    const tg = trns && trns.length >= 2 ? trns[1] : -1;
    for (let i = 0, j = 0; i < samples.length; i++, j += 4) {
      rgba[j] = rgba[j + 1] = rgba[j + 2] = samples[i];
      rgba[j + 3] = samples[i] === tg ? 0 : 255;
    }
  } else if (type === 3) {
    for (let i = 0, j = 0; i < samples.length; i++, j += 4) {
      const idx = samples[i];
      rgba[j] = plte[idx * 3]; rgba[j + 1] = plte[idx * 3 + 1]; rgba[j + 2] = plte[idx * 3 + 2];
      rgba[j + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  }
  return { rgba, width: w, height: h };
}

// --------------------------------------------------------------- filters
// Write row `cur` filtered by `type` into `out` (both length stride).
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  for (let x = 0; x < n; x++) {
    const a = x >= bpp ? cur[x - bpp] : 0;
    const b = prev ? prev[x] : 0;
    const c = prev && x >= bpp ? prev[x - bpp] : 0;
    let pred;
    if (type === 1) pred = a;
    else if (type === 2) pred = b;
    else if (type === 3) pred = (a + b) >> 1;
    else pred = paeth(a, b, c);
    out[x] = (cur[x] - pred) & 255;
  }
}
const sbyte = (b) => (b < 128 ? b : b - 256);
function rowMinsumCost(frow) {
  let s = 0;
  for (let i = 0; i < frow.length; i++) { const v = sbyte(frow[i]); s += v < 0 ? -v : v; }
  return s;
}
// fewest distinct neighbouring byte pairs in the row
const PAIR_SEEN = new Uint32Array(65536);
let pairStamp = 0;
function rowPairsCost(frow) {
  pairStamp++;
  if (pairStamp >= 0xfffffffe) { PAIR_SEEN.fill(0); pairStamp = 1; }
  let s = 0;
  for (let i = 1; i < frow.length; i++) {
    const p = (frow[i - 1] << 8) | frow[i];
    if (PAIR_SEEN[p] !== pairStamp) { PAIR_SEEN[p] = pairStamp; s++; }
  }
  return s;
}
// Filter a whole image (rows of `stride` bytes) under one strategy:
// a fixed filter number 0..4, or -1 (per-row minimum signed sum) / -2
// (per-row fewest distinct neighbouring byte pairs).
function filterImage(rows, w, h, stride, bpp, strategy) {
  const out = new Uint8Array((stride + 1) * h);
  const scratch = [new Uint8Array(stride), new Uint8Array(stride), new Uint8Array(stride),
                   new Uint8Array(stride), new Uint8Array(stride)];
  for (let y = 0; y < h; y++) {
    const cur = rows.subarray(y * stride, (y + 1) * stride);
    const prev = y > 0 ? rows.subarray((y - 1) * stride, y * stride) : null;
    const o = y * (stride + 1);
    if (strategy >= 0) { // fixed filter number
      filterRowInto(strategy, cur, prev, bpp, scratch[0]);
      out[o] = strategy;
      out.set(scratch[0], o + 1);
    } else {
      const costFn = strategy === -1 ? rowMinsumCost : rowPairsCost;
      let best = 0, bestCost = Infinity;
      for (let f = 0; f < 5; f++) {
        filterRowInto(f, cur, prev, bpp, scratch[f]);
        const c = costFn(scratch[f]);
        if (c < bestCost) { bestCost = c; best = f; }
      }
      out[o] = best;
      out.set(scratch[best], o + 1);
    }
  }
  return out;
}

// -------------------------------------------------------------- analysis
function analyse(rgba, npix) {
  let allOpaque = true, allGrey = true;
  const counts = new Map(); // 32-bit RGBA key -> count, capped tracking
  let manyColours = false;
  // tRNS keying: every non-opaque pixel the same RGBA, with alpha 0
  let transKey = -1, transOk = true, hasTrans = false;
  for (let i = 0; i < npix; i++) {
    const j = i * 4;
    const r = rgba[j], g = rgba[j + 1], b = rgba[j + 2], a = rgba[j + 3];
    if (a !== 255) {
      allOpaque = false; hasTrans = true;
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      if (a !== 0) transOk = false;
      else if (transKey === -1) transKey = key;
      else if (transKey !== key) transOk = false;
    }
    if (r !== g || g !== b) allGrey = false;
    if (!manyColours) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const prev = counts.get(key);
      if (prev === undefined) {
        if (counts.size >= 256) { manyColours = true; counts.clear(); }
        else counts.set(key, 1);
      } else counts.set(key, prev + 1);
    }
  }
  // tRNS colour must not also appear as an opaque pixel
  let trns = null;
  if (hasTrans && transOk && transKey !== -1) {
    const tr = (transKey >>> 24) & 255, tg = (transKey >>> 16) & 255, tb = (transKey >>> 8) & 255;
    let clash = false;
    for (let i = 0; i < npix; i++) {
      const j = i * 4;
      if (rgba[j + 3] === 255 && rgba[j] === tr && rgba[j + 1] === tg && rgba[j + 2] === tb) { clash = true; break; }
    }
    if (!clash) trns = { r: tr, g: tg, b: tb };
  }
  return { allOpaque, allGrey, counts: manyColours ? null : counts, trns };
}

// ---------------------------------------------------------- shape builder
// A shape is one legal PNG encoding of the pixels before filtering:
// {type, bpp, stride, rows (unfiltered bytes), plte, trnsChunk}.
function buildShapes(rgba, w, h, info) {
  const npix = w * h;
  const shapes = [];
  // Dominated shapes are skipped: a palette holds a <=256-colour image in
  // one byte a pixel, so the 3/4-byte channel forms cannot win there; for a
  // grey image the grey forms hold the same samples in fewer bytes than
  // RGB/RGBA ever can.
  const useChannels = !info.counts && !info.allGrey;
  if (useChannels) {
    const rgbaRows = new Uint8Array(npix * 4);
    rgbaRows.set(rgba);
    shapes.push({ type: 6, bpp: 4, stride: w * 4, rows: rgbaRows, plte: null, trnsChunk: null, name: 'rgba' });
  }
  if (useChannels && (info.allOpaque || info.trns)) {
    const rows = new Uint8Array(npix * 3);
    for (let i = 0, j = 0; i < npix; i++, j += 3) {
      rows[j] = rgba[i * 4]; rows[j + 1] = rgba[i * 4 + 1]; rows[j + 2] = rgba[i * 4 + 2];
    }
    let trnsChunk = null;
    if (info.trns) {
      trnsChunk = new Uint8Array(6);
      trnsChunk[1] = info.trns.r; trnsChunk[3] = info.trns.g; trnsChunk[5] = info.trns.b;
    }
    shapes.push({ type: 2, bpp: 3, stride: w * 3, rows, plte: null, trnsChunk, name: info.trns ? 'rgb+trns' : 'rgb' });
  }
  if (info.allGrey) {
    const rows = new Uint8Array(npix);
    for (let i = 0; i < npix; i++) rows[i] = rgba[i * 4];
    if (info.allOpaque || info.trns) {
      let trnsChunk = null;
      if (info.trns) { trnsChunk = new Uint8Array(2); trnsChunk[1] = info.trns.r; }
      shapes.push({ type: 0, bpp: 1, stride: w, rows, plte: null, trnsChunk, name: info.trns ? 'grey+trns' : 'grey' });
    }
    const ga = new Uint8Array(npix * 2);
    for (let i = 0; i < npix; i++) { ga[i * 2] = rgba[i * 4]; ga[i * 2 + 1] = rgba[i * 4 + 3]; }
    shapes.push({ type: 4, bpp: 2, stride: w * 2, rows: ga, plte: null, trnsChunk: null, name: 'greyalpha' });
  }
  if (info.counts) {
    // three palette orders: by count, by luminance, by first occurrence
    const entries = [...info.counts.entries()]; // [key, count] in first-seen order
    const lum = (k) => 2126 * ((k >>> 24) & 255) + 7152 * ((k >>> 16) & 255) + 722 * ((k >>> 8) & 255);
    const orders = [
      [...entries].sort((x, y) => y[1] - x[1]),
      [...entries].sort((x, y) => lum(x[0]) - lum(y[0]) || y[1] - x[1]),
      entries,
      // non-opaque entries first (by alpha, then count): keeps the tRNS
      // chunk short and groups the background indices together
      [...entries].sort((x, y) => {
        const ta = (x[0] & 255) === 255 ? 1 : 0;
        const tb = (y[0] & 255) === 255 ? 1 : 0;
        if (ta !== tb) return ta - tb;
        if (ta === 0 && (x[0] & 255) !== (y[0] & 255)) return (x[0] & 255) - (y[0] & 255);
        return y[1] - x[1];
      }),
    ];
    const seenOrders = new Set();
    for (const order of orders) {
      const indexOf = new Map();
      const plte = new Uint8Array(order.length * 3);
      const alphas = new Uint8Array(order.length);
      order.forEach(([key], idx) => {
        indexOf.set(key, idx);
        plte[idx * 3] = (key >>> 24) & 255;
        plte[idx * 3 + 1] = (key >>> 16) & 255;
        plte[idx * 3 + 2] = (key >>> 8) & 255;
        alphas[idx] = key & 255;
      });
      let sig = '';
      for (let i = 0; i < plte.length; i++) sig += plte[i] + ',';
      if (seenOrders.has(sig)) continue;
      seenOrders.add(sig);
      const rows = new Uint8Array(npix);
      for (let i = 0; i < npix; i++) {
        const key = ((rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3]) >>> 0;
        rows[i] = indexOf.get(key);
      }
      // tRNS for palette: alphas, trailing opaque entries trimmed
      let tlen = alphas.length;
      while (tlen > 0 && alphas[tlen - 1] === 255) tlen--;
      const trnsChunk = tlen > 0 ? alphas.slice(0, tlen) : null;
      // the first palette order is screened with every filter strategy;
      // later orders, usually close also-rans, with the cheap strong ones
      const first = shapes.every((s) => s.type !== 3);
      shapes.push({ type: 3, bpp: 1, stride: w, rows, plte, trnsChunk, name: 'palette', strategies: first ? null : [0, -1, -2] });
    }
  }
  return shapes;
}

// --------------------------------------------------------------- encoding
const STRATEGIES = [0, 1, 2, 3, 4, -1, -2]; // none, sub, up, avg, paeth, minsum, pairs
function zlibTry(buf, level, strategy) {
  const opts = { level, memLevel: 9 };
  if (strategy !== undefined) opts.strategy = strategy;
  return deflateSync(buf, opts);
}
// Per-image deterministic budget for the optimal-parse pass, in filtered
// positions given the full DP treatment. Every image gets the same cap, so
// no image starves the ones after it.
const OPT_BUDGET_PER_IMAGE = 900000;

function encodeImage(rgba, w, h) {
  const info = analyse(rgba, w * h);
  const shapes = buildShapes(rgba, w, h, info);
  let best = null; // {size, shape, filtered, stream}
  for (const shape of shapes) {
    const overhead = pngOverhead(shape.plte, shape.trnsChunk);
    // Screen every filter variant by deflating a prefix of it at level 6:
    // a cheap stand-in that, unlike a byte-entropy estimate, can see the
    // LZ matches an unfiltered variant lives on.
    const screened = [];
    for (const s of shape.strategies ?? STRATEGIES) {
      const data = filterImage(shape.rows, w, h, shape.stride, shape.bpp, s);
      const prefix = data.subarray(0, Math.min(data.length, 262144));
      const probe = deflateSync(prefix, { level: 6, memLevel: 8 });
      screened.push({ s, data, probe: probe.length });
    }
    screened.sort((a, b) => a.probe - b.probe);
    for (const v of screened.slice(0, 2)) {
      const stream = zlibTry(v.data, 9);
      const size = overhead + stream.length;
      if (!best || size < best.size) best = { size, shape, filtered: v.data, stream };
    }
    const top = screened[0];
    const streamF = zlibTry(top.data, 9, ZC.Z_FILTERED);
    const sizeF = overhead + streamF.length;
    if (!best || sizeF < best.size) best = { size: sizeF, shape, filtered: top.data, stream: streamF };
  }
  // last squeeze: my own optimal-parse deflate over the winning stream
  if (best) {
    try {
      const stream = optDeflate(best.filtered, Math.min(OPT_BUDGET_PER_IMAGE, best.filtered.length));
      if (stream && stream.length < best.stream.length) {
        best = { ...best, stream, size: best.size - (best.stream.length - stream.length) };
      }
    } catch { /* keep the zlib winner */ }
  }
  return buildPng(w, h, best.shape.type, best.shape.plte, best.shape.trnsChunk, best.stream);
}

function fallbackPng(rgba, w, h) {
  const data = filterImage(rgba, w, h, w * 4, 4, 4);
  return buildPng(w, h, 6, null, null, deflateSync(data, { level: 9 }));
}

// ------------------------------------------------------------------ main
const ids = readdirSync(IN_DIR).sort();
for (const id of ids) {
  const src = join(IN_DIR, id, 'image.png');
  let out;
  try {
    const { rgba, width, height } = decodeInput(new Uint8Array(readFileSync(src)));
    out = encodeImage(rgba, width, height);
  } catch (err) {
    try {
      const { rgba, width, height } = decodeInput(new Uint8Array(readFileSync(src)));
      out = fallbackPng(rgba, width, height);
    } catch {
      continue; // unreadable input: nothing exact can be written
    }
  }
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'image.png'), out);
}
