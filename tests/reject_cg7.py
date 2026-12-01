"""Broken inputs and runs for the exit-code fixes of v1.1.0 (code review CG7, same kind of gap in other checkers): each must be rejected.

Usage (from the repository root):
  python -X utf8 tests/reject_cg7.py               # all targets, under a minute
  python -X utf8 tests/reject_cg7.py only_d31 gate_d40x

Each target runs in a scratch copy under work/reject_cg7/<target>/ (certificates/, verifier/ and independent/ are not touched).
A target counts as rejected only if the exit code is not 0 and the output contains the expected reason.
  only_d31    d31_tests.py --only zzz (no test matches)
  only_d40    d40_tests.py --only zzz
  only_d37    d37_tet_n05_tests.py --only zzz
  only_d37f   d37_tet_n05_far_tests.py --only zzz
  only_d86, only_d87oct, only_d87dod
              d86_tests.py, d87_oct_tests.py, d87_dod_tests.py --only zzz (added after a further code reading, CG6)
  count0      d16d_tests.py icoinoct 0 (no test points)
  gate_d40x   the exit-code check of d40x_tests.py on the stored d40x_tests.json with one R3X mismatch put in
  gate_d45x   the same for d45x_dodintet_tests.py with tX2 "ok" set to false
  handover    independent/p1kc_tet_handover.py with the number of L leaves of d40x_far.json changed from 268 to 269
  verdict     independent/test_verdict.py run with python -O (the final verdict refuses -O)
Before the fixes (v1.1.0 candidate as of commit 960d62c88, run on 2026-12-01): only_d31, only_d40, only_d37 and only_d37f
exited with 0; count0 stopped with a TypeError (exit 1, no reason given); gate_d40x and gate_d45x had no such check
(the exit code was 0 unless the chain failed); handover printed the counts and exited with 0; verdict.py is new.
"""
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

os.environ["PYTHONINTMAXSTRDIGITS"] = "0"
ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
V = ROOT / "verifier"
IND = ROOT / "independent"
SCRATCH = ROOT / "work" / "reject_cg7"


def prep(name, prefixes):
    run = SCRATCH / name
    if run.exists():
        shutil.rmtree(run)
    run.mkdir(parents=True)
    for f in V.glob("*.py"):
        shutil.copy2(f, run / f.name)
    for f in CERT.iterdir():
        if f.is_file() and f.name.startswith(tuple(prefixes)):
            shutil.copy2(f, run / f.name)
    return run


def run(cwd, args, flags=(), env=None, limit=600):
    t = time.time()
    p = subprocess.run([sys.executable, "-B", "-X", "utf8", *flags] + args, cwd=cwd, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=limit, env=dict(os.environ, **(env or {})))
    return p.returncode, p.stdout + p.stderr, time.time() - t


def t_only_d31():
    d = prep("only_d31", ["d31_"])
    return run(d, ["d31_tests.py", "--only", "zzz"]), "no test was run"


def t_only_d40():
    d = prep("only_d40", ["d40_"])
    return run(d, ["d40_tests.py", "--only", "zzz"]), "no test was run"


def t_only_d37():
    d = prep("only_d37", ["d37_tet_n05_"])
    return run(d, ["d37_tet_n05_tests.py", "--only", "zzz"], env={"D37_R0": "1/16"}), "no test was run"


def t_only_d37f():
    d = prep("only_d37f", ["d37_tet_n05_"])
    return run(d, ["d37_tet_n05_far_tests.py", "--name", "d37_tet_n05_far_r16", "--loc", "d37_tet_n05_local_r16",
                   "--only", "zzz"], env={"D37_R0": "1/16"}), "no test was run"


def t_only_d86():
    d = prep("only_d86", ["d86_"])
    return run(d, ["d86_tests.py", "--only", "zzz"]), "no test was run"


def t_only_d87oct():
    d = prep("only_d87oct", ["d87_oct_"])
    return run(d, ["d87_oct_tests.py", "--only", "zzz"]), "no test was run"


def t_only_d87dod():
    d = prep("only_d87dod", ["d87_dod_"])
    return run(d, ["d87_dod_tests.py", "--only", "zzz"]), "no test was run"


def t_count0():
    d = prep("count0", ["d16d_icoinoct_"])
    return run(d, ["d16d_tests.py", "icoinoct", "0"]), "no test points"


GATE_RUNNER = r'''
import json, sys
src = open(sys.argv[1], encoding="utf-8").read()
body = src[src.index("    ran = a.only.split"):]
body = "\n".join(l[4:] for l in body.splitlines())
res = json.load(open(sys.argv[2], encoding="utf-8"))
exec(sys.argv[3], {"res": res})                       # the injected error
class A:
    only = ",".join(res)
exec(body, {"a": A, "res": res, "sys": sys})
'''


def t_gate(name, script, record, inject):
    d = prep(name, [record])
    (d / "gate_runner.py").write_text(GATE_RUNNER, encoding="utf-8")
    return run(d, ["gate_runner.py", script, record, inject]), "test(s) FAILED"


def t_gate_d40x():
    return t_gate("gate_d40x", "d40x_tests.py", "d40x_tests.json", 'res["R3X"]["T_S"]["mismatch"] = 1')


def t_gate_d45x():
    return t_gate("gate_d45x", "d45x_dodintet_tests.py", "d45x_dodintet_tests.json", 'res["tX2"]["ok"] = False')


def prep_independent(name, records):
    run_ = SCRATCH / name
    if run_.exists():
        shutil.rmtree(run_)
    (run_ / "independent").mkdir(parents=True)
    (run_ / "certificates").mkdir()
    for f in IND.glob("*.py"):
        shutil.copy2(f, run_ / "independent" / f.name)
    for r in records:
        shutil.copy2(CERT / r, run_ / "certificates" / r)
    return run_


def t_handover():
    d = prep_independent("handover", ["d40x_far.boxes.jsonl.gz", "d40x_local.json", "d40x_far.json"])
    p = d / "certificates" / "d40x_far.json"
    rec = json.loads(p.read_text(encoding="utf-8"))
    rec["leaves"]["L"] = 269
    p.write_text(json.dumps(rec), encoding="utf-8")
    return run(d / "independent", ["p1kc_tet_handover.py"]), "far record 269"


def t_verdict():
    d = prep_independent("verdict", [])
    return run(d / "independent", ["test_verdict.py"], flags=["-O"]), "run without -O"


TARGETS = dict(only_d31=t_only_d31, only_d40=t_only_d40, only_d37=t_only_d37, only_d37f=t_only_d37f,
               only_d86=t_only_d86, only_d87oct=t_only_d87oct, only_d87dod=t_only_d87dod, count0=t_count0,
               gate_d40x=t_gate_d40x, gate_d45x=t_gate_d45x, handover=t_handover, verdict=t_verdict)


def main(names):
    bad = 0
    for nm in names:
        (rc, out, sec), reason = TARGETS[nm]()
        ok = rc != 0 and reason in out
        bad += not ok
        last = (out.strip().splitlines() or [""])[-1][:150]
        print(f"[{'rejected' if ok else 'NOT REJECTED'}] {nm}: exit {rc}, {sec:.0f} s, expected reason {'found' if reason in out else 'MISSING'}: {last}",
              flush=True)
    print("== all broken inputs rejected" if not bad else f"== {bad} broken input(s) NOT rejected", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    names = sys.argv[1:] or list(TARGETS)
    unknown = [n for n in names if n not in TARGETS]
    if unknown:
        sys.exit(f"unknown targets {unknown}; choose from {list(TARGETS)}")
    sys.exit(main(names))
