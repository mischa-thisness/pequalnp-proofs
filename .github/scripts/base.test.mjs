// node --test .github/scripts/base.test.mjs
// THE PINNED LIBRARY (SEC-6): base.sh runs here on a stand-in lean/.lake/packages. The pinned digest passes; a changed
// .olean, an added one, a link, or a manifest with no line is a FAULT; the cache tool's own modules are outside the
// digest. The lock file of the repository pins the toolchain lean/lean-toolchain names.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync, mkdtempSync, mkdirSync, rmSync, symlinkSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const SCRIPT = fileURLToPath(new URL('./base.sh', import.meta.url));
const LOCK = readFileSync(new URL('../base.lock', import.meta.url), 'utf8');
const run = (args, opts = {}) => spawnSync('bash', [SCRIPT, ...args], { encoding: 'utf8', ...opts });

function setup() {
  const d = mkdtempSync(join(tmpdir(), 'pnp-base-'));
  const lean = join(d, 'lean');
  const put = (rel, text) => { const f = join(lean, rel); mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, text); };
  put('lake-manifest.json', '{"packages": []}\n');
  const lib = (pkg) => `.lake/packages/${pkg}/.lake/build/lib/lean`;
  put(`${lib('mathlib')}/Mathlib.olean`, 'm');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean`, 'a');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean.server`, 'b');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean.private`, 'c');
  put(`${lib('mathlib')}/Mathlib/Logic/Basic.olean.hash`, 'not hashed');
  put(`${lib('mathlib')}/Cache/IO.olean`, 'cache tool');
  put(`${lib('batteries')}/Batteries.olean`, 'bt');
  put(`${lib('batteries')}/Batteries/Tactic/OpenPrivate.olean`, 'compiled here');
  const line = () => { const r = run(['packages', lean]); assert.equal(r.status, 0, r.stdout + r.stderr); return r.stdout.trim(); };
  const verify = (lock) => { writeFileSync(join(d, 'base.lock'), lock); return run(['verify-packages', lean, join(d, 'base.lock')]); };
  return { d, lean, lib, put, line, verify, done: () => rmSync(d, { recursive: true, force: true }) };
}

test('base.sh packages: one lock line, the manifest hash and the digest', () => {
  const t = setup();
  try {
    assert.match(t.line(), /^packages [0-9a-f]{64} [0-9a-f]{64}$/);
  } finally { t.done(); }
});

test('verify-packages: the pinned library passes; a changed, an added or a linked file is a FAULT', () => {
  const t = setup();
  try {
    const lock = `# pins\n${t.line()}\n`;
    let r = t.verify(lock);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    assert.match(r.stdout, /^the compiled library: digest [0-9a-f]{64} of 5 files \(the pinned one\)$/m);
    // Outside the digest: the cache tool's own modules and Lake's hash files.
    t.put(`${t.lib('mathlib')}/Cache/IO.olean`, 'rebuilt');
    t.put(`${t.lib('batteries')}/Batteries/Tactic/OpenPrivate.olean`, 'rebuilt');
    t.put(`${t.lib('mathlib')}/Mathlib/Logic/Basic.olean.hash`, 'rewritten by a replay');
    r = t.verify(lock);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    // A changed .olean.private.
    t.put(`${t.lib('mathlib')}/Mathlib/Logic/Basic.olean.private`, 'C');
    r = t.verify(lock);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: the compiled library is not the pinned one \(digest [0-9a-f]{64} of 5 files, .+ pins [0-9a-f]{64}\); nothing was built$/);
    t.put(`${t.lib('mathlib')}/Mathlib/Logic/Basic.olean.private`, 'c');
    assert.equal(t.verify(lock).status, 0);
    // An added module.
    t.put(`${t.lib('mathlib')}/Mathlib/Planted.olean`, 'x');
    assert.equal(t.verify(lock).status, 1);
    rmSync(join(t.lean, t.lib('mathlib'), 'Mathlib', 'Planted.olean'));
    assert.equal(t.verify(lock).status, 0);
    // A link in a build folder.
    symlinkSync('Mathlib.olean', join(t.lean, t.lib('mathlib'), 'Linked.olean'));
    r = t.verify(lock);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: a link is in the compiled library under /);
  } finally { t.done(); }
});

test('verify-packages: a manifest with no line in the lock file is a FAULT', () => {
  const t = setup();
  try {
    const r = t.verify(`packages ${'0'.repeat(64)} ${'1'.repeat(64)}\n`);
    assert.equal(r.status, 1);
    assert.match(r.stdout.trim(), /^FAULT: .+ pins no compiled library for this lake-manifest\.json \(sha256 [0-9a-f]{64}\)/);
  } finally { t.done(); }
});

test('base.lock: the toolchain lean/lean-toolchain names is pinned, and the library of lake-manifest.json', () => {
  const tc = readFileSync(new URL('../../lean/lean-toolchain', import.meta.url), 'utf8').trim();
  const pins = LOCK.split('\n').filter((l) => l && !l.startsWith('#')).map((l) => l.split(' '));
  for (const p of pins) assert.ok(['toolchain', 'packages', 'archive'].includes(p[0]), `an unknown record: ${p.join(' ')}`);
  const t = pins.filter((p) => p[0] === 'toolchain' && p[1] === tc);
  assert.equal(t.length, 1, `no single toolchain line for ${tc}`);
  assert.match(t[0][2], /^[0-9a-f]{64}$/);
  const r = spawnSync('sha256sum', [], { input: readFileSync(new URL('../../lean/lake-manifest.json', import.meta.url)), encoding: 'utf8' });
  const m = r.stdout.split(' ')[0];
  assert.equal(pins.filter((p) => p[0] === 'packages' && p[1] === m && /^[0-9a-f]{64}$/.test(p[2])).length, 1, `no single packages line for lake-manifest.json ${m}`);
});
