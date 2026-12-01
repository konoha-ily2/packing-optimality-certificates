"""Check the six polynomials of Table 2 of the paper (Theorem 2.3, Remark rem:irred): degree, irreducibility over Q,
the number of real roots, that the stated interval holds exactly one root, and which root it is.

  python -X utf8 verifier/p1_table2.py      (about 10 s, 1 CPU; prints one line per check and the count of failures;
                                             --out FILE also writes the report; exit code 1 if a check fails)

The polynomials are read from the files named in the caption of Table 2 (certificates/f6_*.json,
certificates/d45_dodintet_step0.json; the script looks next to itself first, then in ../certificates).
Root counts use Sturm sequences in exact rational arithmetic (SymPy count_roots); irreducibility uses python-flint.
None of this is used in the proof of the equalities (Section 6.7): there s0 is defined as the root of P in the interval,
so the count "exactly one root in the interval" is what makes that definition sound.
2026-11-30, written by Claude (Opus 5.5)."""
import os as _os, sys as _sys  # records hold large integers: lift the 4,300-digit int/str limit of Python >= 3.10.7 (#150 review, 3.3.1)
_os.environ["PYTHONINTMAXSTRDIGITS"] = "0"
if hasattr(_sys, "set_int_max_str_digits"):
    _sys.set_int_max_str_digits(0)
if _sys.flags.optimize:   # -O or PYTHONOPTIMIZE would remove the assert checks (CG4)
    raise SystemExit("run without -O and without PYTHONOPTIMIZE: the checks use assert")
import argparse, json, os, sys
import sympy as sp
from flint import fmpz_poly

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = None
z = sp.Symbol("z")
FAIL = []


def say(*a):
    print(*a)
    if OUT:
        print(*a, file=OUT); OUT.flush()


def find(name):
    for d in (HERE, os.path.join(HERE, "..", "certificates")):
        p = os.path.join(d, name)
        if os.path.exists(p):
            return p
    raise FileNotFoundError(name)


def check(case, what, expected, got):
    ok = expected == got
    if not ok:
        FAIL.append((case, what))
    say(f"   {'ok  ' if ok else 'FAIL'} {what}: expected {expected}, got {got}")


def from_expr(e):
    return [int(v) for v in reversed(sp.Poly(sp.sympify(e), z).all_coeffs())]


def load():
    """Coefficients from low degree, as in the files."""
    cases = {"tetintet": ([19, 231, -1296, 2528, -2112, 576], "the quintic printed in Table 2")}
    a = json.load(open(find("d45_dodintet_step0.json"), encoding="utf-8"))["0a"]
    cases["dodintet"] = (from_expr(a["s0_minpoly"].split(":", 1)[-1]), "d45_dodintet_step0.json, key 0a/s0_minpoly")
    cases["dodintet P_w"] = (from_expr(a["w_minpoly"].split(":", 1)[-1]), "d45_dodintet_step0.json, key 0a/w_minpoly")
    for c, f in [("cubindod", "f6_cubindod_minpoly.json"), ("icoinico", "f6_icoinico_poly.json"),
                 ("dodindod", "f6_dodindod_poly.json"), ("octinoct", "f6_octinoct_poly.json")]:
        cases[c] = ([int(v) for v in json.load(open(find(f), encoding="utf-8"))["coeffs_low_to_high"]], f)
    return cases


# Table 2: degree, interval, number of real roots counted (all, or positive only), number of those above the interval,
# leading coefficient (None: monic), longest coefficient in digits (None: not stated)
TABLE2 = {
    "tetintet": (5, ("1.9535", "1.9536"), 3, "real", 0, "576", None),
    "dodintet": (16, ("8.4777", "8.4778"), None, "real", None, None, None),
    "dodintet P_w": (8, ("11.9894", "11.9895"), 8, "real", 1, None, None),
    "cubindod": (32, ("0.9155", "0.9156"), 4, "real", 0, None, 10),
    "icoinico": (48, ("1.9630", "1.9631"), 14, "real", 1, "14354522194636613615616", 40),
    "dodindod": (28, ("1.9875", "1.9876"), 6, "real", 1, "332788858880", 23),
    "octinoct": (20, ("1.9331", "1.9332"), 4, "positive", 1, None, None),
}


def run(case, coeffs, src):
    deg, (lo, hi), nroots, kind, above, lead, digits = TABLE2[case]
    say(f"\n== {case}  ({src})")
    P = fmpz_poly(coeffs)
    check(case, "degree", deg, P.degree())
    _, fac = P.factor()
    check(case, "irreducible over Q (python-flint factor)", "yes",
          "yes" if len(fac) == 1 and fac[0][1] == 1 else str([(f.degree(), e) for f, e in fac]))
    if lead is not None:
        check(case, "leading coefficient", lead, str(coeffs[-1]))
    elif case in ("cubindod",):
        check(case, "monic", 1, coeffs[-1])
    if digits is not None:
        check(case, "longest coefficient (digits)", digits, max(len(str(abs(x))) for x in coeffs))
    sP = sp.Poly(list(reversed(coeffs)), z)
    a, b = sp.Rational(lo), sp.Rational(hi)
    check(case, f"roots in [{lo}, {hi}] (Sturm, exact)", 1, sP.count_roots(a, b))
    check(case, f"no root at the ends {lo}, {hi}", (False, False), (sP.eval(a) == 0, sP.eval(b) == 0))
    if nroots is not None:
        n = sP.count_roots() if kind == "real" else sP.count_roots(0, sp.oo) - (1 if sP.eval(0) == 0 else 0)
        check(case, f"{kind} roots (Sturm)", nroots, n)
    if above is not None:
        name = {0: "the largest", 1: "the second largest"}[above]
        check(case, f"{kind} roots above the interval ({name} is s0)", above, sP.count_roots(b, sp.oo))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", help="also write the report to this file")
    args = ap.parse_args()
    if args.out:
        OUT = open(args.out, "w", encoding="utf-8")
    cs = load()
    for case, (c, src) in cs.items():
        run(case, c, src)
    # dodintet: w0 = sqrt2 s0. P(s) is (a constant times) P_w(sqrt2 s) P_w(-sqrt2 s), so w / sqrt2 is a root of P for every
    # root w of P_w; the interval of P_w divided by sqrt2 lies inside that of P, which holds one root of P: that root is w0 / sqrt2.
    lo, hi = TABLE2["dodintet"][1]; wlo, whi = TABLE2["dodintet P_w"][1]
    r2 = sp.sqrt(2)
    say("\n== dodintet: w0 = sqrt2 s0")
    c = sp.Rational("11.989419")   # c < sqrt2 * 8.4778 (checked as c^2 < 2 * 8.4778^2)
    pwp = sp.Poly(list(reversed(cs["dodintet P_w"][0])), z)
    check("dodintet", "the root of P_w in [11.9894, 11.9895] lies in [11.9894, 11.989419] (Sturm)", 1,
          pwp.count_roots(sp.Rational(wlo), c))
    check("dodintet", "[11.9894, 11.989419] / sqrt2 lies in [8.4777, 8.4778]", True,
          bool(2 * sp.Rational(lo) ** 2 < sp.Rational(wlo) ** 2 and c ** 2 < 2 * sp.Rational(hi) ** 2))
    s = sp.Symbol("s")
    pw = sp.Poly(list(reversed(cs["dodintet P_w"][0])), z).as_expr()
    ps = sp.Poly(list(reversed(cs["dodintet"][0])), z).as_expr().subs(z, s)
    q = sp.cancel(sp.expand(pw.subs(z, r2 * s) * pw.subs(z, -r2 * s)) / ps)
    check("dodintet", "P_w(sqrt2 s) P_w(-sqrt2 s) is a constant times P(s)", True, q.free_symbols == set() and q != 0)
    say(f"\n== {len(FAIL)} failed" + (": " + ", ".join(f"{c} / {w}" for c, w in FAIL) if FAIL else ""))
    sys.exit(1 if FAIL else 0)
