#!/usr/bin/env node
// THE DEFINITIONS GATE. The definitions root (lean/PEqualNP/Defs.lean and lean/PEqualNP/Defs/) fixes what every posted
// statement means, so an added definitions file may only add definitions:
//
//   node .github/scripts/defs-gate.mjs text <file.lean>...
//     The text rule for a NEW definitions file (library-build.yml, full mode; tests.yml). Read with comments and string
//     literals blanked: no instance other than Decidable, DecidableEq, DecidablePred or DecidableRel (also through
//     `deriving`); no priority, no notation or other new syntax (notation, infix, macro, syntax, elab, ...), no
//     `attribute` command except `attribute [local instance] <names>`, no `@[...]` other than reducible,
//     instance_reducible, irreducible or inline; no set_option, axiom, sorry, unsafe, extern, implemented_by, no
//     command that runs code (initialize, run_cmd, #eval, any `#` command). Exit 0 when every file passes; otherwise
//     exit 1 and one `REFUSED: <file>:<line>: <reason>` line per problem (at most 40).
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const ALLOWED_CLASSES = new Set(['Decidable', 'DecidableEq', 'DecidablePred', 'DecidableRel']);
const ALLOWED_ATTRS = new Set(['reducible', 'instance_reducible', 'irreducible', 'inline']);
// Words a definitions file never needs: each changes how other text reads, adds an axiom, or runs code at compile time.
const FORBIDDEN = [
  'priority', 'default_instance', 'set_option', 'axiom', 'sorry', 'sorryAx', 'admit', 'unsafe', 'extern', 'implemented_by',
  'notation', 'notation3', 'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'macro', 'macro_rules', 'syntax', 'elab',
  'elab_rules', 'declare_syntax_cat', 'binder_predicate', 'unif_hint', 'export', 'initialize', 'builtin_initialize',
  'run_cmd', 'run_elab', 'run_meta', 'native_decide', 'ofReduceBool', 'lcProof', 'simproc', 'dsimproc',
];
const IDENT = /[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*/y;

// The text with comments (line, block, nested, doc) and string literals replaced by spaces; line breaks are kept, so a
// position still names its line.
export function strip(text) {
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
    } else if (text[i] === '"') {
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
// `:=`. Null when the header ends (`:=`, `where`, `|`) before such a `:`.
function instanceClass(code, from) {
  const open = '([{⦃⟨'; const close = ')]}⦄⟩'; let depth = 0;
  for (let j = from; j < code.length; j++) {
    const c = code[j];
    if (open.includes(c)) depth++;
    else if (close.includes(c)) depth--;
    else if (depth === 0 && c === ':' && code[j + 1] === '=') return null;
    else if (depth === 0 && c === ':') {
      let k = j + 1; while (/\s/.test(code[k] ?? '')) k++;
      while (code[k] === '(' || code[k] === '@') { k++; while (/\s/.test(code[k] ?? '')) k++; }
      IDENT.lastIndex = k; const m = IDENT.exec(code);
      return m ? m[0] : '';
    } else if (depth === 0 && (c === '|' || (/^where(?![A-Za-z0-9_'!?])/.test(code.slice(j, j + 6)) && !isIdentChar(code[j - 1])))) return null;
  }
  return null;
}

export function checkDefsText(text) {
  const code = strip(text); const problems = [];
  // A reason may quote a name from the file: one line, no control character, cut short.
  const say = (pos, msg) => problems.push({ line: lineOf(code, pos), msg: msg.replace(/[\u0000-\u001F\u007F]/g, ' ').slice(0, 300) });
  if (/[\u202A-\u202E\u2066-\u2069\u200B-\u200F]/.test(text)) say(0, 'an invisible or direction-changing character');
  // Every identifier-like token, `#` commands and `@[` included.
  const tok = /@\[|#[A-Za-z_]+|[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*/g;
  for (let m; (m = tok.exec(code));) {
    const w = m[0]; const at = m.index;
    if (at > 0 && isIdentChar(code[at - 1]) && w !== '@[') continue;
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
      tok.lastIndex = eol < 0 ? code.length : eol;
    } else if (w === 'instance') {
      const cls = instanceClass(code, at + w.length);
      if (cls === null) say(at, 'an instance whose class could not be read (write `instance ... : Decidable ...`)');
      else if (!ALLOWED_CLASSES.has(cls)) say(at, `an instance of ${cls || 'an unreadable class'} (allowed: ${[...ALLOWED_CLASSES].join(', ')})`);
    } else if (w === 'deriving') {
      const eol = code.indexOf('\n', at); let rest = code.slice(at + w.length, eol < 0 ? code.length : eol);
      rest = rest.replace(/^\s*instance\b/, '').replace(/\bfor\b[\s\S]*$/, '');
      for (const c of rest.split(',').map((s) => s.trim()).filter(Boolean)) {
        if (!ALLOWED_CLASSES.has(c)) say(at, `deriving ${c} (allowed: ${[...ALLOWED_CLASSES].join(', ')})`);
      }
      tok.lastIndex = eol < 0 ? code.length : eol;
    }
  }
  return problems;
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
  console.error('usage: defs-gate.mjs text <file.lean>...');
  return 2;
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  try { process.exitCode = main(process.argv.slice(2)); } catch (e) { console.log(`REFUSED: ${e.message}`); process.exitCode = 1; }
}
