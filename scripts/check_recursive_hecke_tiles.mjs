// DASHI local recursive host. See Docs/proofs/HeckeGliderTiles.md.
// Trusted code only. Packages are data. No remote modules or network access.
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';
import { createHash, randomBytes, createCipheriv, createDecipheriv } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import assert from 'node:assert/strict';

const stages = [6, 12, 36, 72];
const rights = ['compute', 'spawn'];
// (module (func (export "mul") (param i64 i64) (result i64)
//   local.get 0 local.get 1 i64.mul))
const wasm = Buffer.from('0061736d0100000001070160027e7e017e03020100070701036d756c00000a09010700200020017e0b', 'hex');
const {instance: {exports: {mul}}} = await WebAssembly.instantiate(wasm);

function cid(bytes) {
  // CIDv1, raw, sha2-256, multibase base32 lower case.
  const raw = Buffer.concat([Buffer.from([1, 0x55, 0x12, 32]),
    createHash('sha256').update(bytes).digest()]);
  let bits = 0, acc = 0, out = 'b';
  const alphabet = 'abcdefghijklmnopqrstuvwxyz234567';
  for (const byte of raw) {
    acc = (acc << 8) | byte;
    bits += 8;
    while (bits >= 5) out += alphabet[(acc >>> (bits -= 5)) & 31];
  }
  return bits ? out + alphabet[(acc << (5-bits)) & 31] : out;
}

function seal(data, key) {
  const iv = randomBytes(12);
  const c = createCipheriv('aes-256-gcm', key, iv);
  const body = Buffer.concat([c.update(JSON.stringify(data)), c.final()]);
  const bytes = Buffer.concat([iv, c.getAuthTag(), body]);
  return {id: cid(bytes), bytes};
}

function open(pkg, expected, key) {
  assert.equal(cid(pkg.bytes), expected, 'CID mismatch');
  const b = Buffer.from(pkg.bytes);
  const d = createDecipheriv('aes-256-gcm', key, b.subarray(0,12));
  d.setAuthTag(b.subarray(12,28));
  return JSON.parse(Buffer.concat([d.update(b.subarray(28)), d.final()]));
}

function tauPower(p, first, e) {
  let x = 1n, y = first;
  for (let i=1; i<e; i++) [x,y] = [y, mul(first, y)-mul(p**11n, x)];
  return e ? y : x;
}

function polynomial(a, b) {
  let c = 0;
  while (b) {
    if (b & 1) c ^= a;
    b >>>= 1;
    a <<= 1;
  }
  return c;
}

function eigen(n) {
  let a=0, b=0;
  while (n>1 && n%2===0) { a++; n/=2; }
  while (n>1 && n%3===0) { b++; n/=3; }
  assert.equal(n,1);
  return mul(tauPower(2n,-24n,a), tauPower(3n,252n,b));
}

function check(row, depth, previous, priorTau) {
  const {n, a, b, tau, sigma, place, multiplier, clock} = row;
  assert.equal(n, stages[depth]);
  assert.ok(Number.isInteger(a) && a>=1 && a<=3 && Number.isInteger(b) && b>=1 && b<=2);
  assert.equal(2**a * 3**b, n);
  assert.equal(mul(tauPower(2n,-24n,a),tauPower(3n,252n,b)), BigInt(tau));
  const step = n / (stages[depth-1] ?? 1);
  const expected = [];
  let adjusted = mul(priorTau, eigen(step));
  if (depth>0) {
    const i = n/(step*step);
    const weight = BigInt(step)**11n;
    expected.push([i, Number(weight), Number(eigen(i))]);
    adjusted -= mul(weight, eigen(i));
  }
  assert.deepEqual(row.corrections, expected, 'incorrect Hecke corrections');
  assert.equal(adjusted, BigInt(tau));
  let sum = 0n;
  for (let d=1; d<=n; d++) if (n%d===0) sum += BigInt(d)**11n;
  assert.equal(sum.toString(), sigma);
  assert.equal(multiplier, [49,7,11,7][depth]);
  assert.equal(polynomial(previous, multiplier), place);
  assert.deepEqual(clock, [[4,1,1],[3,2,2],[5,3,3],[2,4,4]][depth]);
  assert.equal(row.predecessor,n-1);
  assert.equal(row.ogg, [5,11,71].includes(n-1));
}

// DASHI shared-index extension. Attribution and boundaries in GliderIndexTriangle.md.
function checkBinding(row, depth, prior) {
  const {epoch, labels, values, edge} = row.binding;
  assert.equal(epoch, depth, 'wrong epoch');
  const indices = [0,1,2,3];
  assert.deepEqual([...edge].sort(), indices, 'nonbijective edge');
  assert.deepEqual([...labels].sort(), [1,2,3,6], 'missing label');
  const factors = new Map([[1,1],[2,7],[3,11],[6,49]]);
  assert.deepEqual(values, labels.map(g => polynomial(row.place, factors.get(g))),
    'false chart');
  if (!depth) {
    assert.deepEqual(edge, indices);
    assert.deepEqual(labels, [1,2,3,6]);
    return;
  }
  for (const i of indices) {
    const j = edge[i];
    assert.equal(prior.labels[i], labels[j], 'shared index changed');
    assert.equal(polynomial(prior.values[i],row.multiplier), values[j],
      'register transport failed');
  }
}

function spawn(data) {
  return new Promise((resolve,reject) => {
    const worker = new Worker(new URL(import.meta.url), {workerData: data});
    let value;
    worker.once('message', reply => { value = reply; });
    worker.once('error', reject);
    worker.once('exit', code => {
      if (code || !value) reject(new Error('worker exited without receipt'));
      else resolve(value);
    });
  });
}

async function host({blocks, expected, key, depth, remaining, allow, previous, priorTau, priorBinding}) {
  assert.ok(Number.isInteger(remaining) && remaining>0 && depth<4, 'depth exhausted');
  const [head, ...tail] = blocks;
  const {row, child, require} = open(head, expected, key);
  assert.ok(require.every(r => allow.includes(r)), 'denied capability');
  assert.ok(require.includes('compute'));
  check(row, depth, previous, priorTau);
  checkBinding(row, depth, priorBinding);
  const receipt = {binding: row.binding, n: row.n, tau: row.tau, cid: expected};
  if (depth===3) {
    assert.equal(child, null);
    assert.equal(tail.length, 0);
    return [receipt];
  }
  assert.ok(require.includes('spawn') && child && tail.length, 'missing child grant');
  const next = await spawn({blocks: tail, expected: child, key, depth: depth+1,
    remaining: remaining-1, allow: require.filter(r => depth<2 || r!=='spawn'),
    priorBinding: row.binding, priorTau: BigInt(row.tau), previous: row.place});
  return [receipt, ...next];
}

if (!isMainThread) {
  parentPort.postMessage(await host(workerData));
} else {
  const script = fileURLToPath(new URL('./check_glider_index_triangle.py', import.meta.url));
  const rows = JSON.parse(execFileSync(process.env.PYTHON || 'python3', [script], {encoding:'utf8'}));
  const key = randomBytes(32);
  function pack(data) {
    const blocks = [];
    for (const row of data.toReversed()) {
      blocks.unshift(seal({row, child: blocks[0]?.id ?? null,
        require: blocks.length ? rights : ['compute']}, key));
    }
    return {blocks, expected: blocks[0].id, key, depth:0, remaining:4, allow:rights, priorTau:1n, previous:1};
  }
  const root = pack(rows);
  const result = await spawn(root);
  assert.deepEqual(result.map(r => r.n), stages);
  assert.deepEqual(result.map(r => r.cid), root.blocks.map(b => b.id));
  for (let i=0; i<4; i++) {
    const j = result.reduce((slot, item) => item.binding.edge[slot], i);
    assert.equal(result[3].binding.labels[j], result[0].binding.labels[i]);
  }
  const damaged = structuredClone(root);
  damaged.blocks[1].bytes[29] ^= 1;
  await assert.rejects(spawn(damaged), /CID mismatch/);
  await assert.rejects(spawn({...root, remaining:3}), /depth exhausted/);
  await assert.rejects(spawn({...root, allow:['compute']}), /denied capability/);
  await assert.rejects(spawn({...root, key:randomBytes(32)}), /authenticat/i);
  const wrong = structuredClone(rows);
  wrong[3].tau = wrong[2].tau * -24;
  await assert.rejects(spawn(pack(wrong)), /strictly equal/);
  const missing = structuredClone(rows);
  missing[2].corrections = [];
  await assert.rejects(spawn(pack(missing)), /incorrect Hecke corrections/);
  const swap = structuredClone(rows);
  // Swap two intermediate slots, then undo it on the next edge.
  // This preserves both the terminal permutation and the token count.
  const [a,b] = swap[1].binding.edge;
  swap[1].binding.edge.splice(0,2,b,a);
  const e = swap[2].binding.edge;
  [e[a],e[b]] = [e[b],e[a]];
  const end = data => [0,1,2,3].map(i => data.reduce((s,r)=>r.binding.edge[s],i));
  assert.deepEqual(end(swap), end(rows));
  await assert.rejects(spawn(pack(swap)), /shared index changed/);
  const duplicate = structuredClone(rows);
  duplicate[1].binding.edge[0] = duplicate[1].binding.edge[1];
  await assert.rejects(spawn(pack(duplicate)), /nonbijective edge/);
  const stale = structuredClone(rows);
  stale[3].binding.epoch = 2;
  await assert.rejects(spawn(pack(stale)), /wrong epoch/);
  const falseChart = structuredClone(rows);
  falseChart[2].binding.values[1] += 1;
  await assert.rejects(spawn(pack(falseChart)), /false chart/);
  console.log('Validated recursive stages', result.map(r=>r.n), 'and ten rejection tests');
}
