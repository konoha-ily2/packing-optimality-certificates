# A15 stage 3: write the data of the exact configuration for the upper bound (UpperX). Design notes §18 (plan/A15_design.md, in the authors' working tree).
# 2026-12-06, written by Claude (Opus 5.5). No third-party review; not a formal proof (decisions are made by Lean's decide +kernel).
#
# The configuration is built the same way as S5 of stage 0 (pp/a15/stage0.py):
#   piece 1: rotation M(q)/|q|² (q is the quaternion of centre T_S, scaled to integer polynomials in g), translation t1 = T1/(dT·N) (N = |q|²)
#   piece 2: identity rotation, translation t2 = T2/d2
#   normal of the separating plane n ∝ nI = (99, 99, 100)
#   t1, t2 are the vertices, farthest in the direction of n, of the translation polytope cut out by the 3 container faces (piece in S5).
# Rows (same expressions as the Bools of UpperX in Lean; each shows ≤ 0. Zero via the cofactor W (a = Q5·W), negative via the upper end of gIv ≤ 0):
#   row1 l f = SD·dT·Σ_ij b_fi·vt_lj·Mp_ij + 2·SD·Σ_i b_fi·T1_i − dT·SUP·Np
#   row2 l f = SD·d2·Σ_i b_fi·vt_li + 2·SD·Σ_i b_fi·T2_i − d2·SUP
#   sep i j  = d2·dT·Σ_km nI_k·Mp_km·vt_im + 2·d2·Σ_k nI_k·T1_k − Np·(dT·d2·Σ_k nI_k·vt_jk + 2·dT·Σ_k nI_k·T2_k)
# Output: lean/PackLean/A15/UpperData.lean (qW, T1, dT, T2, d2, cofactor tables)
# Usage: python -X utf8 lean/tools/a15/export_upper.py [--check-only]
import os, sys, math, argparse
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
# In the public repository (lean/tools/a15/ there) the data are in certificates/ and the d40x modules in verifier/.
PUB = os.path.isdir(os.path.join(ROOT, "certificates")) and os.path.isdir(os.path.join(ROOT, "verifier"))
sys.path.insert(0, HERE if PUB else os.path.join(ROOT, "pp", "a15"))
import stage0 as S0  # noqa: E402

DST = os.path.join(os.environ.get("A15_OUT") or os.path.join(ROOT, "lean", "PackLean", "A15"), "UpperData.lean")  # A15_OUT: for the rebuild.py comparison
VT = S0.VT
BS = S0.BS
NI = (99, 99, 100)
SD = 20568


def trim(a):
    return S0.trim(a)


def add(*xs):
    n = max((len(x) for x in xs), default=0)
    return trim([sum((x[j] if j < len(x) else 0) for x in xs) for j in range(n)])


def mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def sc(a, c):
    return trim([x * c for x in a])


def fl(a, g=0.6538775063181558):
    return float(sum(float(x) * g ** j for j, x in enumerate(a)))


def mp_of(q):
    w, a, b, c = q
    return [[add(mul(w, w), mul(a, a), sc(mul(b, b), -1), sc(mul(c, c), -1)), sc(add(mul(a, b), sc(mul(w, c), -1)), 2), sc(add(mul(a, c), mul(w, b)), 2)],
            [sc(add(mul(a, b), mul(w, c)), 2), add(mul(w, w), sc(mul(a, a), -1), mul(b, b), sc(mul(c, c), -1)), sc(add(mul(b, c), sc(mul(w, a), -1)), 2)],
            [sc(add(mul(a, c), sc(mul(w, b), -1)), 2), sc(add(mul(b, c), mul(w, a)), 2), add(mul(w, w), sc(mul(a, a), -1), sc(mul(b, b), -1), mul(c, c))]]


def piece(Mx, Qx, S):
    """Same as piece in S5: the 4 vertices t (×Qx, rational coefficients)."""
    import numpy as np
    Hn = []
    for f in range(4):
        vals = [add(*[sc(Mx[i][j], BS[f][i] * VT[v][j]) for i in range(3) for j in range(3)]) for v in range(4)]
        best = max(range(4), key=lambda v: fl(vals[v]))
        for v in range(4):
            if v != best:
                d = add(vals[best], sc(vals[v], -1))
                U, _ = S0.frac_up(d)
                sg = 0 if (not U or S0.cof_zero(U) not in (None, "nonint")) else S0.up_sign(U)
                assert sg in (0, 1), "choice of H"
        Hn.append(vals[best])
    verts = []
    for drop in range(4):
        fs = [f for f in range(4) if f != drop]
        A = [list(BS[f]) for f in fs]
        rhs = [add(mul(S, Qx), sc(Hn[f], -1)) for f in fs]
        d = int(np.round(np.linalg.det(np.array(A, float))))
        Tk = []
        for k in range(3):
            Mk = [[(rhs[i] if j == k else [Fr(A[i][j])]) for j in range(3)] for i in range(3)]
            det = add(mul(Mk[0][0], add(mul(Mk[1][1], Mk[2][2]), sc(mul(Mk[1][2], Mk[2][1]), -1))),
                      sc(mul(Mk[0][1], add(mul(Mk[1][0], Mk[2][2]), sc(mul(Mk[1][2], Mk[2][0]), -1))), -1),
                      mul(Mk[0][2], add(mul(Mk[1][0], Mk[2][1]), sc(mul(Mk[1][1], Mk[2][0]), -1))))
            Tk.append(sc(det, Fr(1, 2 * d)))
        verts.append(Tk)
    return verts


def common(lst):
    d = 1
    for a in lst:
        for x in a:
            d = d * Fr(x).denominator // math.gcd(d, Fr(x).denominator)
    return [trim([int(Fr(x) * d) for x in a]) for a in lst], d


def ilist(v):
    return "[" + ", ".join(str(int(x)) for x in v) + "]"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-only", action="store_true")
    a = ap.parse_args()
    hd, _ = S0.load_local()
    assert hd["centers"][0][0] == "T_S"
    qF = [[Fr(x) for x in comp] for comp in hd["centers"][0][2]]
    qW, Lq = common(qF)                       # the 4 components of q as integer UPs (multiplied by the common denominator Lq)
    SUP, sd = S0.frac_up(hd["s0"])
    assert sd == SD, f"denominator of s0 {sd}"
    S = [Fr(x, SD) for x in SUP]
    Mp = mp_of(qW)
    Np = add(*[mul(x, x) for x in qW])
    I3 = [[[1] if i == j else [] for j in range(3)] for i in range(3)]
    ndot = lambda t: add(*[sc(t[i], Fr(NI[i], 100)) for i in range(3)])
    V1 = piece(Mp, Np, S); V2 = piece(I3, [1], S)
    t1 = min(V1, key=lambda t: fl(ndot(t)) / fl(Np)); t2 = max(V2, key=lambda t: fl(ndot(t)))
    T1, dT = common(t1)
    T2, d2 = common(t2)
    vt = lambda l, j: VT[l][j]
    rows = {}
    for l in range(4):
        for f in range(4):
            r1 = add(sc(add(*[sc(Mp[i][j], BS[f][i] * vt(l, j)) for i in range(3) for j in range(3)]), SD * dT),
                     sc(add(*[sc(T1[i], BS[f][i]) for i in range(3)]), 2 * SD), sc(mul(SUP, Np), -dT))
            r2 = add([SD * d2 * sum(BS[f][i] * vt(l, i) for i in range(3))],
                     sc(add(*[sc(T2[i], BS[f][i]) for i in range(3)]), 2 * SD), sc(SUP, -d2))
            rows[("row1", l, f)] = r1; rows[("row2", l, f)] = r2
    for i in range(4):
        for j in range(4):
            lhs = add(sc(add(*[sc(Mp[k][m], NI[k] * vt(i, m)) for k in range(3) for m in range(3)]), d2 * dT),
                      sc(add(*[sc(T1[k], NI[k]) for k in range(3)]), 2 * d2))
            rhs = mul(Np, add([dT * d2 * sum(NI[k] * vt(j, k) for k in range(3))],
                              sc(add(*[sc(T2[k], NI[k]) for k in range(3)]), 2 * dT)))
            rows[("sep", i, j)] = add(lhs, sc(rhs, -1))
    W = {}
    cnt = {"zero": 0, "neg": 0}
    for k, U in rows.items():
        w = S0.cof_zero(U)
        if w is not None and w != "nonint":
            W[k] = w; cnt["zero"] += 1
        else:
            L, H, _ = S0.up_iv(U, 200)
            assert H <= 0, f"{k}: sign not shown to be ≤ 0"
            W[k] = []; cnt["neg"] += 1
    print(f"rows {len(rows)}: {cnt['zero']} zero, {cnt['neg']} negative, degree of q {max(len(x) for x in qW) - 1}, "
          f"degree of Np {len(Np) - 1}, digits of dT {len(str(dT))}, digits of d2 {len(str(d2))}", flush=True)
    if a.check_only:
        return
    def wtab(name):
        return "[" + ", ".join("[" + ", ".join(ilist(W[(name, x, y)]) for y in range(4)) + "]" for x in range(4)) + "]"
    s = ("-- Generated by lean/tools/a15/export_upper.py. Do not edit by hand.\n"
         "import PackLean.A15.GCore\n\n"
         "/-! Data of the exact configuration for the upper bound (design notes §18). Piece 1: rotation M(q)/|q|², translation T1/(dT·|q|²); piece 2: identity, translation T2/d2. -/\n\n"
         "namespace PackLean.A15.UpperData\n\nopen PackLean.A12\n\n"
         f"/-- Quaternion of centre T_S (integer polynomials in g, multiplied by the common denominator {Lq}). -/\n"
         f"def qW : List UP := [{', '.join(ilist(x) for x in qW)}]\n\n"
         f"def T1 : List UP := [{', '.join(ilist(x) for x in T1)}]\n\ndef dT : Int := {dT}\n\n"
         f"def T2 : List UP := [{', '.join(ilist(x) for x in T2)}]\n\ndef d2 : Int := {d2}\n\n"
         f"/-- Cofactors (for the rows that are 0; [] for negative rows): W1[l][f], W2[l][f], WS[i][j]. -/\n"
         f"def W1 : List (List UP) := {wtab('row1')}\n\ndef W2 : List (List UP) := {wtab('row2')}\n\n"
         f"def WS : List (List UP) := {wtab('sep')}\n\nend PackLean.A15.UpperData\n")
    open(DST, "w", encoding="utf-8", newline="\n").write(s)
    print("wrote", DST, flush=True)


if __name__ == "__main__":
    main()
