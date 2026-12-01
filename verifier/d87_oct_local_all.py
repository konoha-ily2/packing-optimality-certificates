# -*- coding: utf-8 -*-
"""Entry point of stage O1: run the local parts P2, J3, J4 in order, each followed by a check from the record (run and replay of d87_oct_local.py)."""
import os as _os, sys as _sys  # records hold integers of about 6,000 digits: lift the 4,300-digit int/str limit of Python >= 3.10.7 (#150 review, 3.3.1)
_os.environ["PYTHONINTMAXSTRDIGITS"] = "0"
if hasattr(_sys, "set_int_max_str_digits"):
    _sys.set_int_max_str_digits(0)
if _sys.flags.optimize:   # -O or PYTHONOPTIMIZE would remove the assert checks (CG4)
    raise SystemExit("run without -O and without PYTHONOPTIMIZE: the checks use assert")
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.chdir(HERE)
import d87_oct_local as L
if __name__ == "__main__":
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    kinds = sys.argv[2].split(",") if len(sys.argv) > 2 else ["P2", "J3", "J4"]
    for k in kinds:
        st = L.run(k, f"d87_oct_local_{k}", procs, 20, 3000, 2 * 10 ** 6)
        if st["closed"]:
            L._BC.clear(); L.replay(k, f"d87_oct_local_{k}")
    print("== all finished", time.strftime("%H:%M"), flush=True)
