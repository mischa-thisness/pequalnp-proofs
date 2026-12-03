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
import contextlib, importlib.util, io, json, os, re, unicodedata, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
def read(path):
    with open(path, encoding='utf-8') as f: return f.read()
RULES = json.loads(read(os.path.join(ROOT, '.github', 'scripts', 'outside-rules.json')))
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
        src = read(os.path.join(HERE, 'outside-read.py'))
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
        # the categories: the reader tests at least the shared ones, and flags a character of each that UTF-8 can carry
        self.assertLessEqual(set(RULES['invisible_categories']), set(RD.INVISIBLE_CATS))
        samples = {'Cf': (0x00AD, 0x061C, 0x2064, 0xE0041), 'Co': (0xE000, 0xF0000), 'Zl': (0x2028,), 'Zp': (0x2029,), 'Cn': (0x0378, 0x10FFFF)}
        for cat in RULES['invisible_categories']:
            for c in samples.get(cat, ()):
                self.assertEqual(unicodedata.category(chr(c)), cat)
                with self.subTest(category=cat, code_point='U+%04X' % c):
                    self.assertIn('invisible or direction-changing characters', reader_flags((body % chr(c)).encode('utf-8')))
        # honest text is not flagged for it
        honest = 'theorem PEqualNP.Outside.L_x_1 : ∀ n : ℕ, n + 0 = n := by\n  -- α → β, ⟨a, b⟩, \U0001d53d, a b\n  simp\n'
        self.assertNotIn('invisible', reader_flags(honest.encode('utf-8')))
        self.assertNotIn('control characters', reader_flags(honest.encode('utf-8')))

class Copies(unittest.TestCase):
    def test_pnp_reads_the_rules(self):
        # tools/pnp.sh holds no copy of the lists: check, submit, next and value read the shared file.
        src = read(os.path.join(HERE, 'pnp.sh'))
        for use in ('RULES="$ROOT/.github/scripts/outside-rules.json"', 'R["forbidden"]', 'R["raw_words"]', 'R["limit_options"]',
                    'R["control_ranges"]', 'R["invisible_ranges"]', 'R["invisible_categories"]', 'R["statement_words"]', 'R["value"]["token"]', '["max_bytes"]'):
            self.assertIn(use, src)
        for copy in ('simproc|builtin_', '"#eval #check', 'maxRecDepth|maxHeartbeats', '524288', '"@@VALUE@@"'):
            self.assertNotIn(copy, src, 'tools/pnp.sh holds its own copy of a shared rule again')

    def test_lean_statement_words(self):
        src = read(os.path.join(ROOT, 'lean', 'CheckLemma.lean'))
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
            text = read(os.path.join(wf, name))
            caps = re.findall(r'--max-filesize ([0-9]+) \\\n[^\n]*vnd\.github\.raw\+json', text)
            caps += re.findall(r'-le ([0-9]+) \] \|\| \{ echo "[^"]*512 KiB', text)
            for n in caps:
                seen += 1
                self.assertEqual(int(n), RULES['max_bytes'], name)
        self.assertGreaterEqual(seen, 4)

    def test_screens_written_as_escapes(self):
        # ENG-11 for the other copies: a screen written with raw invisible characters can be stripped by an editor or
        # formatter without a visible diff. The reader and pnp.sh write every such character as an escape.
        deny = set(range(0xE0000, 0xE1000)) | {0x034F, 0x115F, 0x1160, 0x180E, 0x3164, 0xFFA0}
        for rel in ('outside-read.py', 'pnp.sh'):
            src = read(os.path.join(HERE, rel))
            raw = ['U+%04X' % ord(c) for c in src if unicodedata.category(c) in ('Cf', 'Zl', 'Zp', 'Co', 'Cn') or ord(c) in deny]
            self.assertEqual(raw, [], 'tools/%s holds raw invisible characters: write them as \\u escapes' % rel)

if __name__ == '__main__':
    unittest.main()
