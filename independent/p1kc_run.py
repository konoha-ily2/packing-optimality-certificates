"""P1kc: run the four symmetric cases in turn with R-hat replaced by d44_rhat.json (environment variable P1KC_RHAT=1). One process at a time.
Exit code 0 only if every case exited with 0 (since v1.1.0; before, the exit codes were only printed)."""
import os, subprocess, sys
D = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(D, 'logs'), exist_ok=True)
env = dict(os.environ, P1KC_RHAT='1')
bad = []
for n in ['cubindod', 'dodindod', 'octinoct', 'icoinico']:
    with open(os.path.join(D, 'logs', 'p1kc_%s.out' % n), 'w', encoding='utf8') as f:
        r = subprocess.run([sys.executable, '-X', 'utf8', os.path.join(D, n + '_check.py')], env=env, stdout=f, stderr=subprocess.STDOUT)
    print(n, r.returncode, flush=True)
    if r.returncode != 0:
        bad.append(n)
print('RESULT: FAIL (%s)' % ', '.join(bad) if bad else 'RESULT: PASS (all four cases)', flush=True)
sys.exit(1 if bad else 0)
