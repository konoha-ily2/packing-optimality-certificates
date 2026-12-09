# A15 stage 1: write the constant data of ConstsX (lean/PackLean/A15/ConstsData.lean). Design notes §3.3 and §7 (plan/A15_design.md, in the authors' working tree).
# 2026-12-05, written by Claude (Opus 5.5).
# Input: the header rows of pp/global_opt/d40x_local.leaves.jsonl.gz and d40x_far.boxes.jsonl.gz (read only).
# A field element is "a polynomial in g with integer coefficients (lowest degree first) + a positive denominator". Decisions are made by Lean's decide +kernel (this script only writes).
# Usage: python -X utf8 lean/tools/a15/export_consts.py
import os, json, gzip, math
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
# In the public repository (lean/tools/a15/ there) the data are in certificates/ and the d40x modules in verifier/.
PUB = os.path.isdir(os.path.join(ROOT, "certificates")) and os.path.isdir(os.path.join(ROOT, "verifier"))
GO = os.path.join(ROOT, "certificates") if PUB else os.path.join(ROOT, "pp", "global_opt")
OUT = os.path.join(os.environ.get("A15_OUT") or os.path.join(ROOT, "lean", "PackLean", "A15"), "ConstsData.lean")  # A15_OUT: for the rebuild.py comparison
Q5L = [171, -264, -156, 188, 81, 8]
PM = [19, 231, -1296, 2528, -2112, 576]        # P(s) = 576s⁵ − 2112s⁴ + 2528s³ − 1296s² + 231s + 19 (lowest degree first)


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def up_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def up_mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def cof(a):
    """The integer-coefficient w with a = Q5·w (raises if not divisible)."""
    a = [Fr(x) for x in trim(a)]
    n = len(Q5L) - 1
    w = [Fr(0)] * max(len(a) - n, 0)
    for d in range(len(a) - 1, n - 1, -1):
        t = a[d] / Q5L[n]
        w[d - n] = t
        for j in range(n + 1):
            a[d - n + j] -= t * Q5L[j]
    assert not any(trim(a)), "not divisible by Q5"
    assert all(x.denominator == 1 for x in w), "cofactor not integral"
    w = [int(x) for x in w]
    return w


def frac_up(lst):
    lst = [Fr(x) for x in lst]
    d = 1
    for x in lst:
        d = d * x.denominator // math.gcd(d, x.denominator)
    return trim([int(x * d) for x in lst]), d


def head(fn):
    with gzip.open(os.path.join(GO, fn), "rt", encoding="utf-8") as f:
        return json.loads(f.readline())


def L(a):
    return "[" + ", ".join(str(x) for x in a) + "]"


def Q(x):
    x = Fr(x)
    return f"({x.numerator}, {x.denominator})"


def main():
    hd = head("d40x_local.leaves.jsonl.gz")
    fh = head("d40x_far.boxes.jsonl.gz")
    assert hd["Q5"] == [8, 81, 188, -156, -264, 171]
    S, Sd = frac_up(hd["s0"])
    A0, A0d = frac_up(hd["a0"])
    A1, A1d = frac_up(hd["a1"])
    assert (S, Sd) == ([61959, 8343, -50283, -19283, -1880], 20568)
    # P(Ŝ)·Sd⁵ = Σ PM_i S^i Sd^(5−i) = Q5·W
    acc, Sp = [], [1]
    for i in range(6):
        acc = up_add(acc, [c * PM[i] * Sd ** (5 - i) for c in Sp])
        Sp = up_mul(Sp, S)
    W = cof(acc)
    assert trim(up_mul(Q5L, W)) == trim(acc)
    fc = {c[0]: c for c in fh["centers"]}
    names, cens, ivs = [], [], []
    for nm, side, comps, kind in hd["centers"]:
        names.append(nm)
        cens.append([frac_up(c) for c in comps])
        ivs.append([(Fr(lo), Fr(hi)) for lo, hi in fc[nm][2]])
        assert fc[nm][1] == side
    o = []
    o.append("/-!\n# A15 stage 1: constants of ConstsX (generated, `lean/tools/a15/export_consts.py`)\n\n"
             "From the header rows of `d40x_local.leaves.jsonl.gz` and `d40x_far.boxes.jsonl.gz`. Polynomials in g lowest degree first, denominators positive.\n-/\n")
    o.append("namespace PackLean.A15.ConstsData\n")
    o.append(f"/-- Numerator of Ŝ(g) (s₀ = Ŝ(g)/{Sd}). -/\ndef SUP : List Int := {L(S)}\ndef SD : Int := {Sd}")
    o.append(f"/-- Numerator and denominator of a0 = (3/2)s₀ − 2. -/\ndef A0UP : List Int := {L(A0)}\ndef A0D : Int := {A0d}")
    o.append(f"/-- Numerator and denominator of a1 = 1 − s₀. -/\ndef A1UP : List Int := {L(A1)}\ndef A1D : Int := {A1d}")
    o.append(f"/-- P(s) (lowest degree first). -/\ndef PL : List Int := {L(PM)}")
    o.append(f"/-- Cofactor in P(Ŝ)·SD⁵ = Q5·PW. -/\ndef PW : List Int := {L(W)}")
    for k in ("s_hi", "a0_hi", "a0_lo", "a1_hi", "a1_lo"):
        o.append(f"def {k.replace('_', '')} : Int × Int := {Q(fh[k])}")
    o.append("/-- Centre names (in the order of the local record). -/\ndef cenNames : List String := [" + ", ".join(json.dumps(n) for n in names) + "]")
    o.append("/-- The 4 components of each centre (polynomial in g, denominator). -/\ndef cens : List (List (List Int × Int)) := [\n  " +
             ",\n  ".join("[" + ", ".join(f"({L(u)}, {d})" for u, d in c) + "]" for c in cens) + "]")
    o.append("/-- Intervals of the centre components in the far record ([lower, upper], rational). -/\ndef cenIv : List (List ((Int × Int) × (Int × Int))) := [\n  " +
             ",\n  ".join("[" + ", ".join(f"({Q(lo)}, {Q(hi)})" for lo, hi in c) + "]" for c in ivs) + "]")
    o.append("end PackLean.A15.ConstsData\n")
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n\n".join(o))
    print("wrote", OUT, "degree of PW", len(W) - 1, "max bits", max(abs(x).bit_length() for x in W))


if __name__ == "__main__":
    main()
