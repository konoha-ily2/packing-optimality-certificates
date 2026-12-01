"""Can the six values of Theorem 2.3 of the paper (Table 2) be written with radicals? (Remark rem:radicals)

  python -X utf8 verifier/p1_galois.py      (about 10 s, 1 CPU; prints the report, --out FILE also writes it)

The polynomials are read from the same files as Table 2 of the paper (certificates/f6_*.json, d45_dodintet_step0.json;
the script looks next to itself first, then in ../certificates). In the paper, s0 is a root of P by the equality proof,
and P is irreducible, so P is the minimal polynomial of s0 (wherever P came from).

Stage 1 (over Q):
  If P is a polynomial in x^2, go down to Q(y) = P(sqrt y) (Gal(P) has Gal(Q) as a quotient). Irreducible => Gal is transitive.
  For primes p that do not divide the leading coefficient and with P mod p squarefree, collect the factorization types
  (Dedekind: a permutation of that cycle type is in Gal).
  If a type has exactly one cycle of prime length q with d/2 < q <= d-3, a power of it is a q-cycle; q > d/2 means no block
  system is kept, so Gal is primitive and by Jordan's theorem Gal contains A_d (not solvable for d >= 5).
  If the discriminant is not a square, Gal = S_d.
Stage 2 (over Q(sqrt D), for cases stage 1 does not decide; D runs over DCAND):
  If at every prime with (D/p) = -1 (sqrt D not in F_p) all cycles of the type have even length, sqrt D in Q(s0) is likely.
  Factor P over Q(sqrt D) (SymPy); if it splits into two factors F, F-bar of degree d/2, then sqrt D in Q(s0).
  Write the coefficients of F as a + b sqrt D (a, b rational); for primes with (D/p) = 1 and each square root r of D mod p,
  factor F mod (p, sqrt D - r) and decide as in stage 1 (Jordan, or an e-cycle, an (e-1)+1 and a transposition => S_e).
  If F has degree <= 4 it is solvable. If Gal(F/Q(sqrt5)) is not solvable, neither is Gal(P/Q(sqrt5)), which has it as a
  quotient, nor Gal(P) which contains Gal(P/Q(sqrt5)).
  For dodintet, which splits into degree 4 over Q(sqrt5), verifier/p1_dodintet_radical.py writes s0 with nested square roots.
Other polynomials: import decide(name, coefficients from low degree).
2026-11-27 (English copy for the bundle 2026-11-29), written by Claude (Opus 5.5)."""
import os as _os, sys as _sys  # records hold integers of about 6,000 digits: lift the 4,300-digit int/str limit of Python >= 3.10.7 (#150 review, 3.3.1)
_os.environ["PYTHONINTMAXSTRDIGITS"] = "0"
if hasattr(_sys, "set_int_max_str_digits"):
    _sys.set_int_max_str_digits(0)
if _sys.flags.optimize:   # -O or PYTHONOPTIMIZE would remove the assert checks (CG4)
    raise SystemExit("run without -O and without PYTHONOPTIMIZE: the checks use assert")
import argparse, json, os
import sympy as sp
from flint import fmpz_poly, nmod_poly
from sympy import primerange, isprime, integer_nthroot, legendre_symbol, sqrt_mod

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = None
PMAX = 20000
z = sp.Symbol("z")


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


def load():
    cases = {"tetintet": [19, 231, -1296, 2528, -2112, 576]}   # the quintic of Table 2
    a = json.load(open(find("d45_dodintet_step0.json"), encoding="utf-8"))["0a"]
    cases["dodintet"] = [int(v) for v in reversed(sp.Poly(sp.sympify(a["s0_minpoly"]), z).all_coeffs())]
    for c, f in [("cubindod", "f6_cubindod_minpoly.json"), ("icoinico", "f6_icoinico_poly.json"),
                 ("dodindod", "f6_dodindod_poly.json"), ("octinoct", "f6_octinoct_poly.json")]:
        cases[c] = [int(v) for v in json.load(open(find(f), encoding="utf-8"))["coeffs_low_to_high"]]
    return cases


def reduce_even(c):
    k = 0
    while len(c) > 1 and all(c[i] == 0 for i in range(1, len(c), 2)):
        c = c[0::2]; k += 1
    return c, k


def jordan(first, d):
    for t, p in sorted(first.items(), key=lambda x: x[1]):
        for q in t:
            if isprime(q) and d / 2 < q <= d - 3 and t.count(q) == 1:
                return q, t, p
    return None


def odd_type(first):
    return next(((t, p) for t, p in sorted(first.items(), key=lambda x: x[1]) if sum(l - 1 for l in t) % 2), None)


def types_Q(q):
    d = len(q) - 1; first = {}; data = []
    for p in primerange(3, PMAX):
        if q[-1] % p == 0:
            continue
        g = nmod_poly(q, p)
        if g.degree() != d:
            continue
        fl = g.factor()[1]
        if any(e > 1 for _, e in fl):
            continue
        t = tuple(sorted((h.degree() for h, _ in fl), reverse=True)); first.setdefault(t, p); data.append((p, t))
    return first, data


def stage1(name, c):
    q, k = reduce_even(c); d = len(q) - 1
    fac = fmpz_poly(q).factor()
    irr = len(fac[1]) == 1 and fac[1][0][1] == 1
    disc = int(fmpz_poly(q).discriminant()); sq = disc > 0 and integer_nthroot(disc, 2)[1]
    say(f"\n== {name}: deg P = {len(c)-1}, times reduced as a polynomial in x^2: {k}, deg Q = {d}, irreducible over Z: {irr}")
    say(f"   disc(Q): sign {'+' if disc > 0 else '-'}, {len(str(abs(disc)))} digits, square: {sq}")
    first, data = types_Q(q)
    say(f"   {len(first)} factorization types (p < {PMAX}, {len(data)} primes)")
    j = jordan(first, d)
    if irr and j and d >= 5:
        say(f"   {j[0]}-cycle: type {'+'.join(map(str, j[1]))} at p={j[2]} -> Gal(Q) contains A_{d}, not solvable -> s0 is not expressible by radicals")
        o = odd_type(first)
        if o and not sq:
            say(f"   odd type {'+'.join(map(str, o[0]))} at p={o[1]}, disc not a square -> Gal(Q) = S_{d}")
        return (f"not solvable (Gal(Q) = S_{d})" if not sq else f"not solvable (Gal(Q) contains A_{d})"), None
    full = [(d,), (d - 1, 1), tuple([2] + [1] * (d - 2))]
    if irr and d >= 5 and all(t in first for t in full):
        say(f"   {d}-cycle at {first[full[0]]}, {d-1}+1 at {first[full[1]]}, transposition at {first[full[2]]} -> Gal(Q) = S_{d}, not solvable -> s0 is not expressible by radicals")
        return f"not solvable (Gal(Q) = S_{d})", None
    say("   not decided by stage 1")
    return None, (q, data)


DCAND = [5, 2, 3, 6, 10, 15, 30, -1, -2, -3, -5, -6, -15, 7, 21, 13]


def full_types(first, e):
    full = [(e,), (e - 1, 1), tuple([2] + [1] * (e - 2))]
    return [first.get(t) for t in full] if all(t in first for t in full) else None


def stage2(name, q, data):
    # candidates for sqrt D in Q(s0): at primes with (D/p) = -1 every cycle of the type has even length
    d = len(q) - 1
    cands = [D for D in DCAND if all(all(x % 2 == 0 for x in t) for p, t in data if legendre_symbol(D % p, p) == -1)]
    say(f"   stage 2: candidates D with sqrt D in Q(s0): {cands}")
    for D in cands:
        rD = sp.sqrt(D); u = sp.Symbol("u")
        fl = sp.factor_list(sp.Poly(list(reversed(q)), z).as_expr(), extension=rD)[1]
        degs = [sp.Poly(g, z).degree() for g, _ in fl]
        say(f"   degrees of the factors over Q(sqrt{D}): {degs}")
        if len(degs) != 2 or degs[0] != d // 2:
            continue
        F = sp.Poly(fl[0][0], z); e = F.degree(); ab = []
        for co in F.all_coeffs():   # split into a + b sqrt D (put u for sqrt D, remainder mod u^2 - D)
            pu = sp.Poly(sp.expand(co).subs(rD, u), u).rem(sp.Poly(u**2 - D, u))
            b = pu.coeff_monomial(u); a = pu.coeff_monomial(1)
            assert sp.Rational(a) == a and sp.Rational(b) == b
            ab.append((sp.Rational(a), sp.Rational(b)))
        den = sp.ilcm(*[x.q for a, b in ab for x in (a, b)])
        AB = [(int(a * den), int(b * den)) for a, b in ab]
        first = {}
        for p in primerange(7, PMAX):
            if (D % p) == 0 or legendre_symbol(D % p, p) != 1:
                continue
            r = sqrt_mod(D % p, p)
            for rr in (r, p - r):
                co = [(a + b * rr) % p for a, b in AB]
                if co[0] == 0:
                    continue
                fac = nmod_poly(list(reversed(co)), p).factor()[1]
                if any(m > 1 for _, m in fac):
                    continue
                t = tuple(sorted((h.degree() for h, _ in fac), reverse=True)); first.setdefault(t, (p, rr))
        say(f"   {len(first)} factorization types of F (degree {e} over Q(sqrt{D}))")
        j = jordan(first, e)
        if j and e >= 5:
            say(f"   {j[0]}-cycle: type {'+'.join(map(str, j[1]))} at (p, sqrt{D} = r) = {j[2]} -> Gal(F/Q(sqrt{D})) contains A_{e}, not solvable -> s0 is not expressible by radicals")
            o = odd_type(first)
            if o:
                say(f"   odd type {'+'.join(map(str, o[0]))} at {o[1]} -> Gal(F/Q(sqrt{D})) = S_{e}")
            return f"not solvable (sqrt{D} in Q(s0), Gal(F/Q(sqrt{D})) = S_{e})" if o else f"not solvable (Gal(F/Q(sqrt{D})) contains A_{e})"
        ft = full_types(first, e)
        if ft and e >= 5:
            say(f"   {e}-cycle at {ft[0]}, {e-1}+1 at {ft[1]}, transposition at {ft[2]} -> Gal(F/Q(sqrt{D})) = S_{e}, not solvable -> s0 is not expressible by radicals")
            return f"not solvable (sqrt{D} in Q(s0), Gal(F/Q(sqrt{D})) = S_{e})"
        if e <= 4:
            say(f"   degree {e} over Q(sqrt{D}) -> expressible by radicals (degree <= 4); the expression is built by p1_dodintet_radical.py")
            return f"solvable (degree {e} over Q(sqrt{D}))"
        say("   -> not decided for this D")
    say("   -> not decided"); return None


def decide(name, c):
    v, rest = stage1(name, c)
    if v is None and rest:
        v = stage2(name, *rest)
    return v


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", help="also write the report to this file")
    a = ap.parse_args()
    if a.out:
        OUT = open(a.out, "w", encoding="utf-8")
    res = {name: decide(name, c) for name, c in load().items()}
    say("\n== summary")
    for k, v in res.items():
        say(f"   {k}: {v or 'undecided'}")
