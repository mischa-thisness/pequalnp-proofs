// node --test tools/checker-version.test.mjs
// THE CHECKER'S VERSION MOVES WITH THE CHECKER (ENG-5). Every verdict records CHECKER_VERSION (the OUTSIDE line and
// the check record of authoritative.yml), so a later bug in the checker can be traced to the verdicts it gave. That
// only works if the version changes whenever what judges changes: tools/check-lean.mjs or lean/CheckLemma.lean.
// tools/checker-versions.txt is the append-only history, one line per version:
//   check-lean <n> lean/CheckLemma.lean=<sha256> tools/check-lean.mjs=<sha256>
// (sha256 of each file's text with LF line ends). This test fails when either file differs from the last line: bump
// CHECKER_VERSION in tools/check-lean.mjs, then append the line this test prints. Tag the merged commit checker-v<n>.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = dirname(dirname(fileURLToPath(import.meta.url)));
const FILES = ['lean/CheckLemma.lean', 'tools/check-lean.mjs'];
const LINE = /^(check-lean (\d+)) lean\/CheckLemma\.lean=([0-9a-f]{64}) tools\/check-lean\.mjs=([0-9a-f]{64})$/;
const sha = (p) => createHash('sha256').update(readFileSync(join(ROOT, p), 'utf8').replace(/\r\n/g, '\n')).digest('hex');
// Read from the text, not imported: importing tools/check-lean.mjs would run the checker.
const version = () => {
  const m = /^export const CHECKER_VERSION = '([^']*)'/m.exec(readFileSync(join(ROOT, 'tools/check-lean.mjs'), 'utf8'));
  assert.ok(m, 'tools/check-lean.mjs has no CHECKER_VERSION line');
  return m[1];
};
const history = () => readFileSync(join(ROOT, 'tools/checker-versions.txt'), 'utf8').split('\n')
  .filter((l) => l.trim() && !l.startsWith('#'));

test('every history line is well formed and the versions only go up', () => {
  const h = history();
  assert.ok(h.length >= 1, 'tools/checker-versions.txt has no version line');
  let last = 0;
  for (const l of h) {
    const m = LINE.exec(l);
    assert.ok(m, `malformed line in tools/checker-versions.txt: ${l}`);
    assert.ok(Number(m[2]) > last, `versions must increase: ${l}`);
    last = Number(m[2]);
  }
});

test('CHECKER_VERSION is the last history line, and the checker files are the ones it records', () => {
  const v = version();
  assert.match(v, /^check-lean \d+$/);
  const m = LINE.exec(history().at(-1));
  const want = `${v} ${FILES[0]}=${sha(FILES[0])} ${FILES[1]}=${sha(FILES[1])}`;
  assert.equal(m[1], v, `CHECKER_VERSION is ${v} but the last line of tools/checker-versions.txt is ${m[1]}; append:\n${want}`);
  assert.equal(history().at(-1), want,
    `lean/CheckLemma.lean or tools/check-lean.mjs changed since ${v} was recorded: bump CHECKER_VERSION in tools/check-lean.mjs ` +
    'and append to tools/checker-versions.txt the line this test then prints (a new version, never an edited line)');
});
