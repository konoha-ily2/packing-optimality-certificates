"""Write s0 of dodintet (n=2) with nested square roots (Remark rem:radicals of the paper).

  python -X utf8 verifier/p1_dodintet_radical.py      (about 2 s; prints the report, --out FILE also writes it)

The degree-8 polynomial P_w of w0 = sqrt2 * s0 (w_minpoly in d45_dodintet_step0.json, the formula under Table 2 of the
paper; the script looks next to itself first, then in ../certificates) splits over Q(sqrt5) into two quartics.
The quartic with root w0 is solved by Ferrari's method: with y = z + a3/4 it becomes y^4 + p y^2 + q y + r, and a root m
in Q(sqrt5) of the resolvent cubic 8m^3 + 8p m^2 + (2p^2 - 8r) m - q^2 = 0 gives
y^4 + p y^2 + q y + r = (y^2 + p/2 + m)^2 - (sqrt(2m) y - q/(2 sqrt(2m)))^2, a product of two quadratics.
The check at the end is exact: the minimal polynomial of sqrt2 * (expression) is compared with P_w.
2026-11-27 (English copy for the bundle 2026-11-29), written by Claude (Opus 5.5)."""
import os as _os, sys as _sys  # records hold integers of about 6,000 digits: lift the 4,300-digit int/str limit of Python >= 3.10.7 (#150 review, 3.3.1)
_os.environ["PYTHONINTMAXSTRDIGITS"] = "0"
if hasattr(_sys, "set_int_max_str_digits"):
    _sys.set_int_max_str_digits(0)
if _sys.flags.optimize:   # -O or PYTHONOPTIMIZE would remove the assert checks (CG4)
    raise SystemExit("run without -O and without PYTHONOPTIMIZE: the checks use assert")
import argparse, json, os
import sympy as sp, mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = None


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


def main():
    mp.mp.dps = 150
    z, y, m = sp.symbols("z y m"); r5 = sp.sqrt(5)
    A = json.load(open(find("d45_dodintet_step0.json"), encoding="utf-8"))["0a"]
    Pw = sp.sympify(A["w_minpoly"].split(":", 1)[1])
    f = sp.lambdify(z, Pw, "mpmath")
    w0 = mp.findroot(f, mp.sqrt(2) * mp.mpf(A["s0"]))
    say("P_w =", Pw); say("w0 =", mp.nstr(w0, 60))

    Q = None
    for g, _ in sp.factor_list(Pw, extension=r5)[1]:
        if abs(sp.lambdify(z, g, "mpmath")(w0)) < mp.mpf(10) ** -100:
            Q = sp.Poly(g, z)
    say("quartic over Q(sqrt5) with root w0:", Q.as_expr())
    c = [sp.radsimp(x / Q.LC()) for x in Q.all_coeffs()]
    a3 = c[1]
    D = sp.Poly(sp.expand(sp.Poly([1] + c[1:], z).as_expr().subs(z, y - a3 / 4)), y)
    p, q, r = [sp.radsimp(D.coeff_monomial(t)) for t in (y**2, y, 1)]
    res = sp.expand(8 * m**3 + 8 * p * m**2 + (2 * p**2 - 8 * r) * m - q**2)
    rf = sp.factor_list(res, m, extension=r5)[1]
    say("degrees of the factors of the resolvent over Q(sqrt5):", [sp.Poly(g, m).degree() for g, _ in rf])
    best = None
    for g, _ in rf:
        if sp.Poly(g, m).degree() != 1:
            continue
        mm = sp.radsimp(sp.solve(g, m)[0])
        say("m =", mm, "~", sp.N(mm, 15))
        if sp.N(mm) <= 0:
            continue
        sq = sp.sqrt(2 * mm)
        for s1 in (1, -1):
            B = -s1 * sq; C = p / 2 + mm + s1 * q / (2 * sq)
            disc = sp.radsimp(B**2 - 4 * C)
            for s2 in (1, -1):
                e = (-B + s2 * sp.sqrt(disc)) / 2 - a3 / 4
                v = sp.N(e, 140)
                if abs(sp.im(v)) < 1e-100 and abs(mp.mpf(str(sp.re(v))) - w0) < mp.mpf(10) ** -100:
                    s_e = sp.radsimp(e / sp.sqrt(2))
                    say(f"match: s1={s1} s2={s2}, inner radicand ~ {sp.N(disc, 15)}")
                    if best is None or len(str(s_e)) < len(str(best)):
                        best = s_e
    say("s0 =", best)
    say("characters", len(str(best)))
    v = sp.N(best, 130)
    say("value to 130 digits:", v)
    say("difference from w0/sqrt2:", mp.nstr(abs(mp.mpf(str(v)) - w0 / mp.sqrt(2)), 5))
    # check the expression itself, not a number: is the minimal polynomial of sqrt2 * expression equal to P_w?
    ok = sp.Poly(sp.minimal_polynomial(best * sp.sqrt(2), z), z).monic() == sp.Poly(Pw, z).monic()
    say("minimal polynomial of sqrt2 * expression = P_w ?", ok)
    return 0 if ok else 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", help="also write the report to this file")
    a = ap.parse_args()
    if a.out:
        OUT = open(a.out, "w", encoding="utf-8")
    raise SystemExit(main())
