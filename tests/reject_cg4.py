"""Injected errors for the fixes of v1.1.0 (code review CG4, docs/verification.md §10): each broken input must be rejected.

Usage (from the repository root):
  python -X utf8 tests/reject_cg4.py            # all eight, about 1 minute
  python -X utf8 tests/reject_cg4.py tube nullL

Each target runs in a scratch copy under work/reject_cg4/<target>/ (certificates/ and verifier/ are not touched).
A target counts as rejected only if the exit code is not 0 and the output contains the expected reason.
  chain_tet   d40x_tests.py --only chain with the three child checkers replaced by stubs that fail
  chain_dod   d45x_dodintet_tests.py --only chain, same
  tube        d45x_dodintet_local.py replay with tube T_B removed from the header of the record
  tube_d45    d45_dodintet_tests.py --only chain with the record d45_dodintet_local_TB replaced by a copy of _TA (tube T_B
              missing); the same chain on the original records must pass first. The far replay is a stub that passes
              (tests/replay_all.py dodintet runs the full chain)
  nullL       d40x_far.py replay with one accepted leaf outside every local cube turned into an L leaf with an empty name
  pair        f6_chain.py octinoct with the "pair" of the local record changed to dodindod
  opt_flag    d40x_tests.py run with python -O
  opt_env     f6_chain.py run with PYTHONOPTIMIZE=1
Before the fixes, chain_tet, chain_dod, tube and nullL exited with 0 (checked on v1.0.1, 2026-11-30).
tube_d45 was added on 2026-12-01: the first fix of tube made the d45 chain reject its own correct records (one tube per record).
"""
import os
import sys
if sys.flags.optimize:   # -O or PYTHONOPTIMIZE would remove the assert checks of the checkers (CG4)
    raise SystemExit("run without -O and without PYTHONOPTIMIZE: the checks use assert")
import gzip
import json
import shutil
import subprocess
import time
from pathlib import Path

os.environ["PYTHONINTMAXSTRDIGITS"] = "0"
ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
V = ROOT / "verifier"
SCRATCH = ROOT / "work" / "reject_cg4"


def prep(name, prefixes, f6_prefixes=()):
    run = SCRATCH / name
    if run.exists():
        shutil.rmtree(run)
    run.mkdir(parents=True)
    for f in V.glob("*.py"):
        shutil.copy2(f, run / f.name)
    for f in CERT.iterdir():
        if f.is_file() and f.name.startswith(tuple(prefixes)):
            shutil.copy2(f, run / f.name)
    if f6_prefixes:
        (run / "f6").mkdir()
        for f in (V / "f6").glob("*.py"):
            shutil.copy2(f, run / "f6" / f.name)
        for f in CERT.iterdir():
            if f.is_file() and f.name.startswith(tuple(f6_prefixes)):
                shutil.copy2(f, run / "f6" / f.name)
    return run


def rd(p):
    with gzip.open(p, "rt", encoding="utf-8") as f:
        return f.read().splitlines()


def wr(p, lines):
    with gzip.open(p, "wt", encoding="utf-8", compresslevel=1) as f:
        f.write("\n".join(lines) + "\n")


def run(cwd, args, flags=(), env=None, limit=1800):
    t = time.time()
    p = subprocess.run([sys.executable, "-B", "-X", "utf8", *flags] + args, cwd=cwd, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=limit, env=dict(os.environ, **(env or {})))
    return p.returncode, p.stdout + p.stderr, time.time() - t


def stub_children(run_dir, names):
    for nm in names:
        (run_dir / nm).write_text('import sys\nprint("stub child: fails on purpose")\nsys.exit(1)\n', encoding="utf-8")


def t_chain_tet():
    d = prep("chain_tet", ["d40x_"])
    stub_children(d, ["d40x_local.py", "d40x_far.py", "d40x_upper.py"])
    return run(d, ["d40x_tests.py", "--only", "chain"]), "chain pass/fail False"


def t_chain_dod():
    d = prep("chain_dod", ["d45x_dodintet_"])
    stub_children(d, ["d45x_dodintet_local.py", "d45x_dodintet_far.py", "d45x_dodintet_upper.py"])
    return run(d, ["d45x_dodintet_tests.py", "--only", "chain"]), "chain pass/fail False"


def t_tube():
    d = prep("tube", ["d45x_dodintet_", "d45_dodintet_upper"])
    p = d / "d45x_dodintet_local.leaves.jsonl.gz"
    ls = rd(p)
    hd = json.loads(ls[0])
    del hd["tubes"]["T_B"]
    wr(p, [json.dumps(hd)] + ls[1:])
    return run(d, ["d45x_dodintet_local.py", "replay"]), "the tubes of the record"


def t_tube_d45():
    d = prep("tube_d45", ["d45_dodintet_local_", "d45_dodintet_upper", "dodintet_n02.json"])
    (d / "d45_dodintet_far.py").write_text('import sys\nif __name__ == "__main__":\n    print("stub child: passes on purpose")\n    sys.exit(0)\n',
                                          encoding="utf-8")
    rc, out, sec = run(d, ["d45_dodintet_tests.py", "--only", "chain"])
    if rc != 0 or "[chain] OK" not in out:
        return (0, "the chain did NOT accept the original records:\n" + out, sec), "(original records)"
    for ext in (".json", ".leaves.jsonl.gz"):
        shutil.copy2(d / f"d45_dodintet_local_TA{ext}", d / f"d45_dodintet_local_TB{ext}")
    rc2, out2, sec2 = run(d, ["d45_dodintet_tests.py", "--only", "chain"])
    return (rc2, f"original records accepted ({sec:.0f} s)\n" + out2, sec + sec2), "the tubes of the record ['T_A'] differ from ['T_B']"


def t_nullL():
    d = prep("nullL", ["d40x_"])
    code = r'''
import gzip, json, sys
sys.dont_write_bytecode = True
import d40x_far as F
p = "d40x_far.boxes.jsonl.gz"
with gzip.open(p, "rt", encoding="utf-8") as f:
    ls = f.read().splitlines()
done = False
for i in range(1, len(ls)):
    r = json.loads(ls[i])
    if r["kind"] == "out" or not (F.n_in_N1(r["lo"], r["hi"]) or F.n_in_P(r["lo"], r["hi"])):
        continue
    for rc in r["recs"]:
        for j, lf in enumerate(rc["leaves"]):
            if lf[3] == "A" and F.in_L(rc["side"], r["lo"], r["hi"], lf[0], lf[1], lf[2]) is None:
                rc["leaves"][j] = [lf[0], lf[1], lf[2], "L", None]; done = True; break
        if done: break
    if done:
        ls[i] = json.dumps(r); break
assert done, "no candidate leaf"
with gzip.open(p, "wt", encoding="utf-8", compresslevel=1) as f:
    f.write("\n".join(ls) + "\n")
print("one accepted leaf outside every local cube is now an L leaf with an empty name")
'''
    rc, out, _ = run(d, ["-c", code])
    if rc:
        return (rc, "the injection itself failed:\n" + out, 0), "(injection)"
    return run(d, ["d40x_far.py", "replay"]), "some leaves failed"


def t_pair():
    d = prep("pair", ["d44_rhat.json"], ["f6_octinoct_"])
    p = d / "f6" / "f6_octinoct_local.json"
    rec = json.loads(p.read_text(encoding="utf-8"))
    rec["pair"] = "dodindod"
    p.write_text(json.dumps(rec, ensure_ascii=False, indent=1), encoding="utf-8")
    return run(d, ["f6_chain.py", "octinoct", "--procs", "1"]), "the local record is for the pair dodindod"


def t_opt_flag():
    d = prep("opt_flag", ["d40x_"])
    return run(d, ["d40x_tests.py", "--only", "chain"], flags=["-O"]), "run without -O"


def t_opt_env():
    d = prep("opt_env", ["d44_rhat.json"], ["f6_octinoct_"])
    return run(d, ["f6_chain.py", "octinoct", "--procs", "1"], env={"PYTHONOPTIMIZE": "1"}), "run without -O"


TARGETS = dict(chain_tet=t_chain_tet, chain_dod=t_chain_dod, tube=t_tube, tube_d45=t_tube_d45, nullL=t_nullL, pair=t_pair,
               opt_flag=t_opt_flag, opt_env=t_opt_env)


def main(names):
    bad = 0
    for nm in names:
        (rc, out, sec), reason = TARGETS[nm]()
        ok = rc != 0 and reason in out
        bad += not ok
        last = (out.strip().splitlines() or [""])[-1]
        print(f"[{nm}] exit {rc}, {'rejected as expected' if ok else 'NOT REJECTED AS EXPECTED'} ({sec:.0f} s)\n    {last}", flush=True)
        if not ok:
            print(out[-3000:], flush=True)
    print(f"== {len(names)} injected errors, {len(names) - bad} rejected as expected", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    args = sys.argv[1:] or list(TARGETS)
    unknown = [a for a in args if a not in TARGETS]
    if unknown:
        sys.exit(f"unknown target(s): {unknown}; choose from {list(TARGETS)}")
    sys.exit(main(args))
