#!/usr/bin/env node
// THE DEFINITIONS GATE. The definitions root (lean/PEqualNP/Defs.lean and lean/PEqualNP/Defs/) fixes what every posted
// statement means, so it changes by ADDITION only, and an added file may only add definitions:
//
//   node .github/scripts/defs-gate.mjs text <file.lean>...
//     The text rule for a NEW definitions file (library-build.yml, full mode; tests.yml). Read with comments and string
//     literals blanked: no instance other than Decidable, DecidableEq, DecidablePred or DecidableRel (also through
//     `deriving`); no priority, no notation or other new syntax (notation, infix, macro, syntax, elab, ...), no
//     `attribute` command except `attribute [local instance] <names>`, no `@[...]` other than reducible,
//     instance_reducible, irreducible or inline; no set_option, axiom, sorry, unsafe, extern, implemented_by, no
//     command that runs code (initialize, run_cmd, #eval, any `#` command); no string literal or «quoted» name, no
//     `open ... renaming`, no declaration named Decidable/DecidableEq/DecidablePred/DecidableRel, no arrow after the
//     class of an instance, and `deriving` lists on one line. Exit 0 when every file passes; otherwise
//     exit 1 and one `REFUSED: <file>:<line>: <reason>` line per problem (at most 40).
//
//   node .github/scripts/defs-gate.mjs append-only <base commit> <head commit> [exceptions file]
//     Run inside a git clone holding both commits (trees only are enough). Exit 1 with one REFUSED line per path when
//     head modifies, deletes or renames a file under lean/PEqualNP/Defs/, or changes lean/PEqualNP/Defs.lean by
//     anything but added `import PEqualNP.Defs.<Name>` lines, unless the exceptions file (default
//     .github/defs-exceptions.txt, read from head) holds a line `<path> <blob of the path at head, or "deleted">
//     <reason>` for exactly those bytes. Added files under Defs/ must pass the text rule. Exit 0 otherwise; the paths
//     an exception let through are printed as `EXCEPTION <path> <blob>` lines, so the run log names them.
//     The exception process is in CONTRIBUTING.md ("Changing the definitions root").
//
//   node .github/scripts/defs-gate.mjs dependents <lean dir> <module>...
//     Every module under <lean dir>/PEqualNP (the fleet and the outside proofs) whose import closure reaches one of the
//     named modules, read as text from the leading import lines, one per line, sorted. These are the modules an
//     exception must rebuild and check again before it is merged.
import { execFileSync } from 'node:child_process';
import { readdirSync, readFileSync } from 'node:fs';
import { join, relative, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

export const DEFS_DIR = 'lean/PEqualNP/Defs/';
export const DEFS_ROOT = 'lean/PEqualNP/Defs.lean';
export const EXCEPTIONS = '.github/defs-exceptions.txt';
const ALLOWED_CLASSES = new Set(['Decidable', 'DecidableEq', 'DecidablePred', 'DecidableRel']);
const ALLOWED_ATTRS = new Set(['reducible', 'instance_reducible', 'irreducible', 'inline']);
// Words a definitions file never needs: each changes how other text reads, adds an axiom, or runs code at compile time.
const FORBIDDEN = [
  'priority', 'default_instance', 'set_option', 'axiom', 'sorry', 'sorryAx', 'admit', 'unsafe', 'extern', 'implemented_by',
  'notation', 'notation3', 'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'macro', 'macro_rules', 'syntax', 'elab',
  'elab_rules', 'declare_syntax_cat', 'binder_predicate', 'unif_hint', 'export', 'initialize', 'builtin_initialize',
  'run_cmd', 'run_elab', 'run_meta', 'native_decide', 'ofReduceBool', 'lcProof', 'simproc', 'dsimproc',
  // `open X renaming a → Decidable` would make an allowed class name stand for any class of X (attacker review).
  'renaming',
];
// Commands that declare a name. A definitions file never declares a name whose last part is an allowed class
// (`namespace X` then `abbrev Decidable := Inhabited` would make `instance : Decidable ..` an Inhabited instance).
const DECLARES = new Set(['def', 'abbrev', 'class', 'structure', 'inductive', 'opaque', 'theorem', 'lemma', 'instance', 'axiom']);
const IDENT = /[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*/y;

// The text with comments (line, block, nested, doc) and string literals replaced by spaces; line breaks are kept, so a
// position still names its line. With { strings: false } only the comments are blanked.
export function strip(text, { strings = true } = {}) {
  let out = ''; let i = 0; const n = text.length;
  const blank = (s) => s.replace(/[^\n]/g, ' ');
  while (i < n) {
    if (text.startsWith('--', i)) {
      let j = text.indexOf('\n', i); if (j < 0) j = n;
      out += blank(text.slice(i, j)); i = j;
    } else if (text.startsWith('/-', i)) {
      let depth = 0; let j = i;
      while (j < n) {
        if (text.startsWith('/-', j)) { depth++; j += 2; } else if (text.startsWith('-/', j)) { depth--; j += 2; if (depth === 0) break; } else j++;
      }
      out += blank(text.slice(i, j)); i = j;
    } else if (strings && text[i] === '"') {
      let j = i + 1;
      while (j < n && text[j] !== '"') j += text[j] === '\\' ? 2 : 1;
      j = Math.min(n, j + 1);
      out += blank(text.slice(i, j)); i = j;
    } else { out += text[i]; i++; }
  }
  return out;
}

const lineOf = (code, pos) => code.slice(0, pos).split('\n').length;
const isIdentChar = (c) => c !== undefined && /[A-Za-z0-9_'!?.]/.test(c);

// The class an instance declaration is of: the first identifier after the first `:` at bracket depth 0 that is not
// `:=`. Null when the header ends (`:=`, `where`, `|`) before such a `:`. '' (unreadable) when the type has an arrow at
// depth 0 after it: `Decidable p → Foo` is an instance of Foo, not of Decidable (attacker review).
function instanceClass(code, from) {
  const open = '([{⦃⟨'; const close = ')]}⦄⟩'; let depth = 0; let cls = null;
  const ends = (j) => code[j] === '|' || (code[j] === ':' && code[j + 1] === '=')
    || (/^where(?![A-Za-z0-9_'!?])/.test(code.slice(j, j + 6)) && !isIdentChar(code[j - 1]));
  for (let j = from; j < code.length; j++) {
    const c = code[j];
    if (open.includes(c)) depth++;
    else if (close.includes(c)) depth--;
    else if (depth === 0 && ends(j)) return cls;
    else if (depth === 0 && cls !== null && (c === '→' || (c === '-' && code[j + 1] === '>'))) return '';
    else if (depth === 0 && c === ':' && cls === null) {
      let k = j + 1; while (/\s/.test(code[k] ?? '')) k++;
      while (code[k] === '(' || code[k] === '@') { k++; while (/\s/.test(code[k] ?? '')) k++; }
      IDENT.lastIndex = k; const m = IDENT.exec(code);
      cls = m ? m[0] : '';
      if (!cls) return '';
    }
  }
  return cls;
}

export function checkDefsText(text) {
  const code = strip(text); const problems = [];
  // A reason may quote a name from the file: one line, no control character, cut short.
  const say = (pos, msg) => problems.push({ line: lineOf(code, pos), msg: msg.replace(/[\u0000-\u001F\u007F]/g, ' ').slice(0, 300) });
  if (/[\u202A-\u202E\u2066-\u2069\u200B-\u200F]/.test(text)) say(0, 'an invisible or direction-changing character');
  // A string or char literal, a raw string or a «quoted» name could make the blanking above misread where code is
  // (`'"'`, `r"\"`, `«"»`, `s!"{..}"`): a definitions file has no text, so none is allowed (attacker review).
  const bare = strip(text, { strings: false });
  for (const m of bare.matchAll(/["«]/g)) say(m.index, m[0] === '"' ? 'a string literal (a definitions file has no text)' : 'a «quoted» name');
  let prev = ''; let prevEnd = 0;
  // Every identifier-like token, `#` commands and `@[` included.
  const tok = /@\[|#[A-Za-z_]+|[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*/g;
  for (let m; (m = tok.exec(code));) {
    const w = m[0]; const at = m.index;
    if (at > 0 && isIdentChar(code[at - 1]) && w !== '@[') continue;
    const declared = DECLARES.has(prev) && !code.slice(prevEnd, at).trim(); prev = w; prevEnd = at + w.length;
    if (declared && ALLOWED_CLASSES.has(w.split('.').at(-1))) { say(at, `a declaration named ${w} (the name of an allowed class)`); continue; }
    if (w.startsWith('#')) { say(at, `the command ${w} (a definitions file runs no command)`); continue; }
    if (FORBIDDEN.includes(w)) { say(at, `${w} (a definitions file adds definitions only)`); continue; }
    if (w === '@[') {
      const end = code.indexOf(']', at); const inner = code.slice(at + 2, end < 0 ? code.length : end);
      for (const a of inner.split(',').map((s) => s.trim())) {
        if (!ALLOWED_ATTRS.has(a)) say(at, `the attribute @[${a}] (allowed: ${[...ALLOWED_ATTRS].join(', ')})`);
      }
      if (end >= 0) tok.lastIndex = end + 1;
    } else if (w === 'attribute') {
      const eol = code.indexOf('\n', at); const rest = code.slice(at, eol < 0 ? code.length : eol);
      if (!/^attribute\s*\[\s*local\s+instance\s*\](\s+[A-Za-z_][A-Za-z0-9_'!?.]*)+\s*$/.test(rest)) {
        say(at, 'an attribute command other than `attribute [local instance] <names>`');
      }
      // The names are read as tokens too: `attribute [local instance] a deriving instance Repr for T` is two commands.
      const close = code.indexOf(']', at);
      tok.lastIndex = close < 0 ? code.length : close + 1;
    } else if (w === 'instance') {
      const cls = instanceClass(code, at + w.length);
      if (cls === null) say(at, 'an instance whose class could not be read (write `instance ... : Decidable ...`)');
      else if (!ALLOWED_CLASSES.has(cls)) say(at, `an instance of ${cls || 'an unreadable class'} (allowed: ${[...ALLOWED_CLASSES].join(', ')})`);
    } else if (w === 'deriving') {
      // The classes are read from this line, up to `for`; what follows `for` is read as tokens again (a second command
      // can follow on the same line). A list that is empty or ends in a comma here goes on below: refused.
      const eol = code.indexOf('\n', at); const line = code.slice(at + w.length, eol < 0 ? code.length : eol);
      const lead = /^\s*instance\b/.exec(line); const from = lead ? lead[0].length : 0;
      const f = /\bfor\b/.exec(line.slice(from)); const list = line.slice(from, f ? from + f.index : line.length);
      const cs = list.split(',').map((s) => s.trim());
      if (!list.trim() || cs.some((c) => !c)) say(at, 'a deriving clause whose classes are not all on its line');
      for (const c of cs.filter(Boolean)) {
        if (!ALLOWED_CLASSES.has(c)) say(at, `deriving ${c} (allowed: ${[...ALLOWED_CLASSES].join(', ')})`);
      }
      tok.lastIndex = at + w.length + (f ? from + f.index + 3 : line.length);
    }
  }
  return problems;
}

// The change to the root file is allowed when every old line is still there, in order, and every added line is one
// `import PEqualNP.Defs.<Name>` (the same rule as library-build.yml's full mode).
export function onlyAddsImports(oldText, newText) {
  const old = oldText.split('\n'); let i = 0;
  for (const line of newText.split('\n')) {
    if (i < old.length && line === old[i]) i++;
    else if (!/^import PEqualNP\.Defs\.[A-Za-z0-9_]+$/.test(line)) return false;
  }
  return i === old.length;
}

export function parseExceptions(text) {
  const allowed = new Map();
  for (const raw of text.split('\n')) {
    const line = raw.trim(); if (!line || line.startsWith('#')) continue;
    const m = /^(\S+)\s+([0-9a-f]{40}|deleted)\s+\S/.exec(line);
    if (!m) throw new Error(`malformed exception line (want: <path> <blob|deleted> <reason>): ${line.slice(0, 200)}`);
    allowed.set(`${m[1]} ${m[2]}`, true);
  }
  return allowed;
}

const runGit = (...a) => execFileSync('git', a, { encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['ignore', 'pipe', 'pipe'] });

export function appendOnly(base, head, exceptionsPath = EXCEPTIONS, git = runGit) {
  const refused = []; const excepted = [];
  let exceptions = new Map();
  let text = '';
  try { text = git('show', `${head}:${exceptionsPath}`); } catch { /* no exceptions file: no exception */ }
  exceptions = parseExceptions(text);
  const out = git('diff', '--no-renames', '--name-status', '-z', base, head, '--', DEFS_ROOT, DEFS_DIR).split('\0');
  const blobAt = (p) => git('rev-parse', `${head}:${p}`).trim();
  for (let k = 0; k + 1 < out.length; k += 2) {
    const status = out[k]; const path = out[k + 1];
    if (status === 'A') {
      if (path.startsWith(DEFS_DIR)) {
        for (const p of checkDefsText(git('show', `${head}:${path}`))) refused.push(`${path}:${p.line}: ${p.msg}`);
      }
      continue;
    }
    if (status === 'M' && path === DEFS_ROOT && onlyAddsImports(git('show', `${base}:${path}`), git('show', `${head}:${path}`))) continue;
    const blob = status === 'D' ? 'deleted' : blobAt(path);
    if (exceptions.has(`${path} ${blob}`)) { excepted.push(`${path} ${blob}`); continue; }
    const what = status === 'D' ? 'deleted' : status === 'M' ? 'modified' : `changed (${status})`;
    refused.push(`${path}: ${what}; the definitions root changes by addition only (an exception needs the line "${path} ${blob} <reason>" in ${exceptionsPath}, see CONTRIBUTING.md)`);
  }
  return { refused, excepted };
}

// The leading import lines of a Lean file (blank lines and comments between them skipped).
// Only the head of the file is read (doubled until the header ends inside it), and each name is copied, so that walking
// 40,000 files keeps no file's text alive.
export function leadingImports(text) {
  for (let len = 65536; ; len *= 2) {
    const mods = []; let ended = false;
    for (const line of strip(text.slice(0, len)).split('\n')) {
      const t = line.trim(); if (!t) continue;
      const m = /^import\s+(.+)$/.exec(t); if (!m) { ended = true; break; }
      for (const x of m[1].trim().split(/\s+/)) mods.push([...x].join(''));
    }
    if (ended || len >= text.length) return mods;
  }
}

export function dependents(leanDir, targets) {
  const imports = new Map();
  const walk = (dir) => {
    for (const e of readdirSync(dir, { withFileTypes: true })) {
      const p = join(dir, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.isFile() && e.name.endsWith('.lean')) {
        const mod = relative(leanDir, p).slice(0, -'.lean'.length).split(sep).join('.');
        imports.set(mod, leadingImports(readFileSync(p, 'utf8')));
      }
    }
  };
  walk(join(leanDir, 'PEqualNP'));
  const hit = new Set(targets); const memo = new Map();
  // Depth first, each module once; a module on the current path (an import cycle, which Lean refuses) counts as not reaching.
  const reaches = (mod) => {
    if (memo.has(mod)) return memo.get(mod);
    memo.set(mod, false);
    const r = (imports.get(mod) ?? []).some((m) => hit.has(m) || reaches(m));
    memo.set(mod, r); return r;
  };
  return [...imports.keys()].filter((m) => !hit.has(m) && reaches(m)).sort();
}

function main(argv) {
  const [mode, ...rest] = argv;
  const report = (lines) => {
    for (const l of lines.slice(0, 40)) console.log(`REFUSED: ${l}`);
    if (lines.length > 40) console.log(`... and ${lines.length - 40} more`);
    return lines.length ? 1 : 0;
  };
  if (mode === 'text' && rest.length) {
    const lines = [];
    for (const f of rest) for (const p of checkDefsText(readFileSync(f, 'utf8'))) lines.push(`${f}:${p.line}: ${p.msg}`);
    return report(lines);
  }
  if (mode === 'append-only' && (rest.length === 2 || rest.length === 3)) {
    const { refused, excepted } = appendOnly(rest[0], rest[1], rest[2]);
    for (const e of excepted) console.log(`EXCEPTION ${e}`);
    return report(refused);
  }
  if (mode === 'dependents' && rest.length >= 2) {
    for (const m of dependents(rest[0], rest.slice(1))) console.log(m);
    return 0;
  }
  console.error('usage: defs-gate.mjs text <file.lean>... | append-only <base> <head> [exceptions file] | dependents <lean dir> <module>...');
  return 2;
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  try { process.exitCode = main(process.argv.slice(2)); } catch (e) { console.log(`REFUSED: ${e.message}`); process.exitCode = 1; }
}
