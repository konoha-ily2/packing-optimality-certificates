"""P1k step 2: dodindod run in the same "interval form" as icoinico (orders 0 and 1 exact, order 2 and above as intervals), as a control.
It is checked that the verdict agrees with the exact form (dodindod_check.py). Run: python -X utf8 dodindod_iv_check.py   (from the independent/ directory)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symeq  # noqa: E402
import verdict  # noqa: E402
from dodindod_check import CFG  # noqa: E402

CFG = dict(CFG, interval_mode=True, fast_levels=True, name='dodindod (interval form)')

if __name__ == '__main__':
    R = symeq.run(CFG)
    print(R)
    sys.exit(verdict.symmetric(R, CFG))
