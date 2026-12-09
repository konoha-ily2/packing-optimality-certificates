# independent/ : an independent re-implementation of the equality checks

This directory holds an independent re-implementation of the checks that the
equalities s* = s0 hold for five of the cases of the paper (two copies of a
Platonic solid in a Platonic solid, n = 2): `cubindod`, `dodindod`, `octinoct`,
`icoinico`, `tetintet`. **`dodintet` is not covered.**

The scripts were written by an AI assistant from the paper alone (Sec. 2-5 and
the appendices of `paper/`) and from the data files in `../certificates/`. The
author did not read the checkers in `../verifier/` while writing them; the two
code bases share nothing. Exact arithmetic uses only Python integers and
`fractions.Fraction` (field elements are polynomials with integer coefficients
modulo the minimal polynomial; signs are decided exactly or by rational
intervals that are refined until the sign is fixed). No python-flint, mpmath or
sympy is used.

It is an additional cross-check. **No proof, certificate or Lean file depends on
it**, and the results below do not replace any check in `../verifier/`.

## What each script does

| script | what it re-checks |
|---|---|
| `cubindod_check.py` | cube in dodecahedron: (i) the equality configuration fits in the container exactly (every inequality is 0 or negative), contacts and a separating plane; (ii) the order-0 values e_k as exact field elements; (iii) the 24 boxes of the neighbourhood (rho0 = 1/4096) by its own acceptance test; (iv) consistency of the constants (rho0, Sbar > C0 s0, P(s0) = 0, decimals of s0, L leaves of the far record) and a control with the target shifted by 2^-100 |
| `dodindod_check.py`, `octinoct_check.py`, `icoinico_check.py` | the same four parts for the symmetric quadratic cases, through the common procedure `symeq.py` (exact order 0 and 1 of the candidate polynomials, exact multipliers w*, acceptance of all neighbourhood boxes, constants, control) |
| `dodindod_iv_check.py`, `octinoct_iv_check.py` | controls: the same two cases run in the "interval form" used for `icoinico` (orders 0 and 1 exact, order 2 and above as rational intervals); the verdict must agree with the exact form |
| `tetintet_check.py` | tetrahedron in tetrahedron: (i) the two-piece configuration from the centres T_S and T_C, (ii) the order-0 values on the arc and kappa, (iii) the 28,946 leaves of the neighbourhood (7 centres) with its own test, (iv) constants and the far numbers |
| `p1kc_tet_handover.py` | the far -> neighbourhood handover of `tetintet`: every L leaf of `d40x_far.boxes.jsonl.gz` satisfies the conditions of Sec. 3.5 of the paper |
| `p1kc_run.py` | runs the four symmetric cases with R-hat replaced by `d44_rhat.json` (environment variable `P1KC_RHAT=1`), one process at a time, logs in `logs/`; exit code 0 only if all four exit with 0 |
| `verdict.py`, `test_verdict.py` | the final verdict of each script (see below) and its test: the results of the recorded runs must pass, 69 broken copies (a box not accepted, no boxes, no candidates, a control that accepts everything, wrong far numbers, ...) must fail |
| `kfield.py`, `lfield.py`, `ufield.py` | exact arithmetic: the field K = Q[x]/(f), its quadratic extension L, and the ring that is not reduced by f (used for `icoinico`) |
| `symeq.py`, `part_local.py`, `part_boxes.py` | the common procedure; `part_local.py` and `part_boxes.py` are the continuation of `cubindod_check.py` (loaded with `exec`) |

## What it does not check

* The far search trees are **not replayed**. Only the numbers recorded in the
  far files (evaluated / accepted / discarded / to local) are compared with the
  paper's table, the kinds of leaves are counted, and every L leaf is checked to
  lie in the neighbourhood (`p1kc_tet_handover.py` does the same for `tetintet`).
  The acceptance of the A and D leaves of the far trees is not re-checked.
* `dodintet` is not covered.
* R-hat (the rounded rotation of Appendix B) is not taken from the paper's data
  by default: the scripts build their own rounding of the optimal quaternion.
  With `P1KC_RHAT=1` they use `d44_rhat.json` instead (`p1kc_run.py`).
* Floating point is used only to *propose* things that are then verified
  exactly: `part_boxes.py` (`cubindod_check.py`) proposes the box multipliers with a
  linear program (`numpy`, `scipy.optimize.linprog`); the proposal is accepted
  only if the exact test `accept()` passes. Numerical values printed for
  display are never used in a decision.

## How to run

Python 3.10 or later. Everything uses the standard library only, **except
`cubindod_check.py`, which also imports `numpy` and `scipy` (see above)**; `psutil` is
optional (it only prints the peak memory). The data are read from
`../certificates/` (and `f6_cubindod_poly.json` from this directory).

```
cd independent
python -X utf8 cubindod_check.py
python -X utf8 dodindod_check.py
python -X utf8 octinoct_check.py
python -X utf8 icoinico_check.py
python -X utf8 tetintet_check.py
python -X utf8 dodindod_iv_check.py
python -X utf8 octinoct_iv_check.py
python -X utf8 p1kc_tet_handover.py
```

Each script prints its steps (`dodindod`, `octinoct`, `icoinico` and the two controls also print a final result dictionary) and stops with an `assert` / exception on some failed checks. Since v1.1.0 every script ends with one line `RESULT: PASS (...)` or `RESULT: FAIL (...): <reasons>` from `verdict.py`, which looks at all collected results once more (accepted / total boxes or leaves, cover, controls, constants, far numbers against the paper's table; an empty result counts as a failure), and the exit code is 0 only after `RESULT: PASS`. Before, a check that only printed `False` or a count (for example boxes that are not accepted) still ended with exit code 0. A run with `P1K_LIMIT` (a sample of the leaves of `tetintet`) and a run with `python -O` end with `RESULT: FAIL`. `python -X utf8 test_verdict.py` tests the verdicts in under a second. Run the scripts one
at a time: each uses about 50 MB.

## Run times (one run each, Windows 11, Python 3.10.5, one core, while other jobs were running)

| script | run time (this run) | remark |
|---|---|---|
| `cubindod_check.py` | about 2.5 min (64 s + 81 s) | |
| `dodindod_check.py` | about 6 min | |
| `octinoct_check.py` | about 9 min | |
| `icoinico_check.py` | about 17.5 min | re-run with the v1.2.0 `symeq.py` on 2026-12-09 (its weights also go through `rel_ival`): `RESULT: PASS`, 174 of 174 boxes accepted, controls 0 of 39 and 39 of 39, same result dictionary as before; 1,785.7 s on a busy machine |
| `tetintet_check.py` | about 2 min | |
| `p1kc_tet_handover.py` | a few seconds | |
| `dodindod_iv_check.py` | about 70 s (69.6 s; 72 of 72 boxes accepted, controls 0 of 64 and 64 of 64) | control only. Before v1.2.0 this run took about 114 min (6,864 s) with the previous `symeq.py`; `rel_ival` now takes a width that is a power of 2, and the result is unchanged; of the five main checks only `icoinico_check.py` calls `rel_ival` |
| `octinoct_iv_check.py` | about 45 s (44.8 s; 1,061 of 1,061 boxes accepted, controls 0 of 109 and 109 of 109) | control only. The translated script was not run before v1.2.0 (expected to take many hours with the previous `symeq.py`) |

The two `*_iv_check.py` controls are optional: they re-run the same cases in the
interval form and are not needed for the five main checks.

The numbers and truth values printed by these runs agree with the logs of the
original Japanese-language scripts that were run before translation (wording of the messages differs; every number and truth value is the same).
