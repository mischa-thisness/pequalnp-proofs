// node --test .github/scripts/fleet-audit.test.mjs
// THE FLEET AUDIT (SEC-9, COR-5, FEAT-14): .github/workflows/fleet-audit.yml builds every module of our own on main as
// the locked account and runs the verifier's audit kind on every statement module as pnpverify. The workflow cannot
// run here; its text is held to the rules the other check workflows keep, and its window of the sample is run.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';

const wf = readFileSync(new URL('../workflows/fleet-audit.yml', import.meta.url), 'utf8');
const authoritative = readFileSync(new URL('../workflows/authoritative.yml', import.meta.url), 'utf8');
const pin = (text, k) => { const m = text.match(new RegExp(`^\\s+${k}: (\\S+)$`, 'm')); assert.ok(m, `no ${k}`); return m[1]; };
const step = (name) => {
  const i = wf.indexOf(`      - name: ${name}\n`);
  assert.ok(i > 0, `no step "${name}"`);
  const j = wf.indexOf('\n      - name: ', i + 1);
  return wf.slice(i, j < 0 ? undefined : j);
};

test('fleet-audit.yml: a hand start, or a schedule that runs only where FLEET_AUDIT_SCHEDULE is on; read-only, no action, no secret', () => {
  assert.match(wf, /^on:\n  workflow_dispatch:\n[\s\S]+?\n  schedule:\n    - cron: '[0-9]+ [0-9]+ \* \* \*'\n\npermissions:\n  contents: read\n\n/m);
  assert.doesNotMatch(wf, /^\s+(push|pull_request|pull_request_target|workflow_run):/m, 'another trigger');
  assert.match(wf, /^ {4}if: github\.event_name == 'workflow_dispatch' \|\| vars\.FLEET_AUDIT_SCHEDULE == 'on'$/m, 'the schedule is not gated');
  assert.doesNotMatch(wf, /^\s+(?:- )?uses:/m, 'uses an action');
  assert.doesNotMatch(wf, /secrets\./, 'names a secret');
  assert.equal(pin(wf, 'ELAN_VERSION'), pin(authoritative, 'ELAN_VERSION'));
  assert.equal(pin(wf, 'ELAN_SHA256'), pin(authoritative, 'ELAN_SHA256'));
  assert.match(wf, /\[ "\$GITHUB_REF" = "refs\/heads\/\$DEFAULT_BRANCH" \] \|\| \{ echo "REFUSED: start this run from \$DEFAULT_BRANCH"; exit 1; \}/);
});

test('fleet-audit.yml: the definitions root and the verifier are built by the trusted step; the fleet only as the locked account', () => {
  const trusted = step('Fetch the prebuilt Mathlib and build the trusted parts (the outside folder aside)');
  assert.match(trusted, /bash "\$W\/base\/\.github\/scripts\/base\.sh" verify-packages \. "\$W\/base\/\.github\/base\.lock"/);
  assert.match(trusted, /set -- checklemma \+Mathlib\n\s+while IFS= read -r m; do case "\$m" in PEqualNP\.Defs\|PEqualNP\.Defs\.\*\) set -- "\$@" "\+\$m" ;; esac; done < "\$W\/in\/modules\.txt"/);
  const lock = step('Lock the tree');
  assert.match(lock, /case "\$p" in Defs\|Outside\) continue ;; esac/, 'the definitions root or the outside folder is writable by the fleet build');
  assert.ok(lock.indexOf('useradd --system --create-home --shell /usr/sbin/nologin pnpverify') < lock.indexOf('chmod -R a+rX,go-w "$W"'));
  assert.match(lock, /PNP_VERIFY_USER=pnpverify \\\n\s+sh "\$W\/base\/\.github\/scripts\/lake-locked\.sh" probe/);
  const build = step('Build the tree as the locked account (the outside folder aside)');
  assert.match(build, /case "\$m" in PEqualNP\.Defs\|PEqualNP\.Defs\.\*\) ;; \*\) set -- "\$@" "\$m" ;; esac; done < "\$W\/in\/modules\.txt"/);
  assert.match(build, /PNP_RW_DIRS="\$PNP_RW_FLEET"[^\n]*\\\n\s+timeout -k 30 "\$limit" sh "\$W\/base\/\.github\/scripts\/lake-locked\.sh" build "\$@"/);
  assert.match(build, /systemd-run --quiet --scope --collect --unit="\$unit" -p MemoryMax="\$\{cap\}K"/);
  assert.match(build, /-type f ! -user outsider -print -quit[^\n]*\|\| code=98/, 'a file the build wrote that is not the locked account\'s');
  assert.match(step('The modules that import outside proofs, with the outside folder present'), /sh "\$W\/base\/\.github\/scripts\/lake-locked\.sh" build "\$m"/);
  assert.match(step('The rotating sample - outside proofs compiled again on the new tree'), /PNP_RW_DIRS="\$PNP_RW_OUTSIDE"[\s\S]+?lake-locked\.sh" build "\$m"/);
});

test('fleet-audit.yml: the audit runs the verifier as pnpverify through lake-locked.sh, and the verdict needs every module to pass', () => {
  const audit = step('The axiom audit of every statement module, as the verifier\'s account');
  assert.match(audit, /AUDIT_LAKE="sh \$W\/base\/\.github\/scripts\/lake-locked\.sh" AUDIT_VERIFIER="\$W\/base\/lean\/\.lake\/build\/bin\/checklemma"/);
  assert.match(audit, /PNP_VERIFY_USER=pnpverify PNP_VERIFY_DIR="\$W\/verify" PNP_VERIFIER="\$W\/base\/lean\/\.lake\/build\/bin\/checklemma"/);
  assert.match(audit, /sh "\$W\/base\/tools\/audit-fleet\.sh" audit -o "\$RUNNER_TEMP\/fleet-audit\.json"/);
  assert.match(audit, /sudo \/usr\/bin\/pkill -KILL -u pnpverify \|\| true/);
  const verdict = step('The verdict');
  assert.match(verdict, /\[ "\$\{ACODE:-\}" = 0 \] && \[ -n "\$\{AN:-\}" \] && \[ "\$\{APASS:-\}" = "\$AN" \] \|\| ok=no/);
  assert.match(verdict, /\[ -n "\$\{DN:-\}" \] && \[ "\$\{DPASS:-\}" = "\$DN" \] \|\| ok=no/);
  assert.match(verdict, /echo "::stop-commands::\$stop"[\s\S]+FLEET-AUDIT-JSON-BEGIN[\s\S]+echo "::\$stop::"/, 'the JSON is printed with workflow commands stopped');
  assert.match(verdict, /\[ "\$ok" = yes \]\s*$/);
});

test('fleet-audit.yml: the sample is a window of the sorted folder that wraps round its end', () => {
  const m = step('The rotating sample - outside proofs compiled again on the new tree').match(/awk -v s="\$start" -v k="\$SAMPLE" -v n="\$all" '([^']+)'/);
  assert.ok(m, 'the window is not where the test looks');
  const input = Array.from({ length: 10 }, (_, i) => `f${i + 1}`).join('\n') + '\n';
  const win = (s, k) => {
    const r = spawnSync('awk', ['-v', `s=${s}`, '-v', `k=${k}`, '-v', 'n=10', m[1]], { input, encoding: 'utf8' });
    assert.equal(r.status, 0, r.stderr);
    return r.stdout.split('\n').filter(Boolean);
  };
  assert.deepEqual(win(0, 3), ['f1', 'f2', 'f3']);
  assert.deepEqual(win(8, 4), ['f1', 'f2', 'f9', 'f10']);
  assert.deepEqual(win(5, 0), []);
  assert.equal(win(3, 25).length, 10, 'a sample larger than the folder takes each file once');
});
