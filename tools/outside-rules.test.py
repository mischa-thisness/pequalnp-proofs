#!/usr/bin/env python3
"""THE SHARED TEXT RULES AND THEIR COPIES (ENG-8): python3 -I tools/outside-rules.test.py

.github/scripts/outside-rules.json holds the text rules of an outside proof file. outside-guard.mjs and tools/pnp.sh
read it; the other places that cannot read it are held to it here, so a rule changed in one place fails this test
instead of drifting:
  - tools/outside-read.py, the stricter reader before a merge, runs alone in a jail of copied files
    (tools/read-parse.sh), so it keeps its own lists. They must stay a SUPERSET of the shared rules: every line the
    shared forbidden list refuses is flagged by the reader, every character the shared screens refuse is flagged, the
    limit options are the same four and the size limit is the same.
  - lean/CheckLemma.lean's statementForbidden is the shared statement_words, word for word.
  - every --max-filesize of a workflow that fetches a proof file is the shared max_bytes.
Offline; reads files only.
"""
import contextlib, importlib.util, io, json, os, re, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
with open(os.path.join(ROOT, '.github', 'scripts', 'outside-rules.json'), encoding='utf-8') as f: RULES = json.load(f)
GUARD_FORBIDDEN = re.compile('|'.join(RULES['forbidden']))

def load_reader():
    spec = importlib.util.spec_from_file_location('outside_read', os.path.join(HERE, 'outside-read.py'))
    rd = importlib.util.module_from_spec(spec); spec.loader.exec_module(rd); return rd
RD = load_reader()

def reader_flags(raw):
    out = io.StringIO()
    with contextlib.redirect_stdout(out): RD.read_bytes(raw, True)
    return out.getvalue()

def code_points(ranges):
    for a, b in ranges:
        lo, hi = int(a, 16), int(b, 16)
        # every point of a short range; the two ends and the middle of a long one
        yield from (range(lo, hi + 1) if hi - lo < 64 else (lo, (lo + hi) // 2, hi))

# Lines that the shared forbidden list refuses, one or more per entry: every raw word in a few contexts, and the shapes
# of the entries that are patterns rather than words.
SHAPES = ['  exact eval% 1', 'type_of% x', '#check_failure x', '#adaptation_note', '  `(tactic| simp)', '`(term| 1)', '$(x)', '%[1]',
          '@[to_additive] theorem a', 'add_comm_x', '  add_foo', ' add_x', '　add_x', 'open Lean in', 'x = Lean.y', '(IO.x)',
          'set_option maxHeartbeats 1', 'set_option pp.all true in', '"s"', '«x»', 'by_elab x', 'register_option', 'proof_wanted t']

class Reader(unittest.TestCase):
    def test_forbidden_superset(self):
        lines = SHAPES + [ctx % w for w in RULES['raw_words'] for ctx in ('%s', '  exact %s', 'x (%s) y', '-- %s')]
        refused = [l for l in lines if GUARD_FORBIDDEN.search(l)]
        self.assertGreater(len(refused), 300)
        missed = [l for l in refused if not RD.FORBIDDEN.search(l)]
        self.assertEqual(missed, [], 'the shared forbidden list refuses these lines and tools/outside-read.py does not flag them')

    def test_limit_options_same(self):
        m = re.fullmatch(r'set_option \((.*)\) \[0-9\]\+ in\(\?!\[A-Za-z0-9_\]\)', RD.LIMIT.pattern)
        self.assertIsNotNone(m, RD.LIMIT.pattern)
        self.assertEqual(m.group(1).replace('\\.', '.').split('|'), RULES['limit_options'])

    def test_size_limit_same(self):
        # Read from the source (a whole file at the limit takes the reader too long for a unit test).
        src = open(os.path.join(HERE, 'outside-read.py'), encoding='utf-8').read()
        m = re.findall(r"if len\(raw\) > ([0-9]+) \* ([0-9]+): flags\.append\('larger than 512 KiB'\)", src)
        self.assertEqual(len(m), 1, 'tools/outside-read.py has no single size check')
        self.assertEqual(int(m[0][0]) * int(m[0][1]), RULES['max_bytes'])
        self.assertEqual(RULES['max_bytes'], 512 * 1024, 'the reader\'s flag says 512 KiB: change its sentence with the limit')

    def test_character_screens_superset(self):
        body = 'theorem PEqualNP.Outside.L_x_1 : True := trivial\n-- a%sb\n'
        for c in code_points(RULES['invisible_ranges']):
            with self.subTest(code_point='U+%04X' % c):
                self.assertIn('invisible or direction-changing characters', reader_flags((body % chr(c)).encode('utf-8')))
        for c in code_points(RULES['control_ranges']):
            if c in (0x0a, 0x0d): continue  # line ends: CRLF is a line ending for both
            with self.subTest(code_point='U+%04X' % c):
                self.assertIn('control characters in the file', reader_flags((body % chr(c)).encode('utf-8')))

class Copies(unittest.TestCase):
    def test_pnp_reads_the_rules(self):
        # tools/pnp.sh holds no copy of the lists: check, submit, next and value read the shared file.
        src = open(os.path.join(HERE, 'pnp.sh'), encoding='utf-8').read()
        for use in ('RULES="$ROOT/.github/scripts/outside-rules.json"', 'R["forbidden"]', 'R["raw_words"]', 'R["limit_options"]',
                    'R["control_ranges"]', 'R["invisible_ranges"]', 'R["statement_words"]', 'R["value"]["token"]', '["max_bytes"]'):
            self.assertIn(use, src)
        for copy in ('simproc|builtin_', '"#eval #check', 'maxRecDepth|maxHeartbeats', '524288', '"@@VALUE@@"'):
            self.assertNotIn(copy, src, 'tools/pnp.sh holds its own copy of a shared rule again')

    def test_lean_statement_words(self):
        src = open(os.path.join(ROOT, 'lean', 'CheckLemma.lean'), encoding='utf-8').read()
        m = re.search(r'def statementForbidden : List String :=\n((?:\s*\(?"[^"]*"(?: \+\+)?\)?.*\n)+)', src)
        self.assertIsNotNone(m, 'lean/CheckLemma.lean has no statementForbidden')
        words = ''.join(re.findall(r'"([^"]*)"', m.group(1))).split()
        self.assertEqual(words, RULES['statement_words'])

    def test_workflow_fetch_limits(self):
        # A proof file's blob is fetched raw (vnd.github.raw+json) with a size cap, and its size is checked with a
        # sentence that says 512 KiB: both numbers are the shared max_bytes. (Other fetches, the desk's row and the
        # API's lists, have their own caps.)
        wf = os.path.join(ROOT, '.github', 'workflows')
        seen = 0
        for name in sorted(os.listdir(wf)):
            if not name.endswith('.yml'): continue
            text = open(os.path.join(wf, name), encoding='utf-8').read()
            caps = re.findall(r'--max-filesize ([0-9]+) \\\n[^\n]*vnd\.github\.raw\+json', text)
            caps += re.findall(r'-le ([0-9]+) \] \|\| \{ echo "[^"]*512 KiB', text)
            for n in caps:
                seen += 1
                self.assertEqual(int(n), RULES['max_bytes'], name)
        self.assertGreaterEqual(seen, 4)

if __name__ == '__main__':
    unittest.main()
