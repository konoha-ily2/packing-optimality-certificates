"""A9q (2026-11-29): convert elements of K = Q(γ) (pp/global_opt/d45x_dodintet_common.KF) to the integer tower
ℤ[φ][√c₁][√c₃] (PackLean/A9q/Tower.lean). Used by export_kdata.py and export_local_x.py.
A tower element is 8 Fractions in the order ((a0 + a1 φ) + (b0 + b1 φ)√c1) + ((c0 + c1 φ) + (d0 + d1 φ)√c1)√c3
(a.a.a, a.a.b, a.b.a, a.b.b, b.a.a, … of the Lean `T`; the same order when converted to FE)."""
from fractions import Fraction as Fr
from math import lcm

C1 = (Fr(18), Fr(3)); C3 = (Fr(6), Fr(3))
def zmul(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def zadd(x, y): return (x[0]+y[0], x[1]+y[1])
def lmul(x, y): return (zadd(zmul(x[0], y[0]), zmul(C1, zmul(x[1], y[1]))), zadd(zmul(x[0], y[1]), zmul(x[1], y[0])))
def ladd(x, y): return (zadd(x[0], y[0]), zadd(x[1], y[1]))
C3L = (C3, (Fr(0), Fr(0)))
def tmul(x, y): return (ladd(lmul(x[0], y[0]), lmul(C3L, lmul(x[1], y[1]))), ladd(lmul(x[0], y[1]), lmul(x[1], y[0])))
def tadd(x, y): return (ladd(x[0], y[0]), ladd(x[1], y[1]))
Z0 = (Fr(0), Fr(0)); L0 = (Z0, Z0)
def tconst(q): return (((Fr(q), Fr(0)), Z0), L0)
def flat(x): return [x[0][0][0], x[0][0][1], x[0][1][0], x[0][1][1], x[1][0][0], x[1][0][1], x[1][1][0], x[1][1][1]]
def unflat(v): return (((v[0], v[1]), (v[2], v[3])), ((v[4], v[5]), (v[6], v[7])))


def basis_mp(dps=80):
    """high-precision values of the 8 basis elements φ^i √c1^j √c3^k (index 4k + 2j + i)"""
    import mpmath as mp
    mp.mp.dps = dps
    ph = (1 + mp.sqrt(5)) / 2
    s1 = mp.sqrt(18 + 3 * ph); s3 = mp.sqrt(6 + 3 * ph)
    return [ph ** (i & 1) * s1 ** ((i >> 1) & 1) * s3 ** ((i >> 2) & 1) for i in range(8)]


def tval(x):
    import mpmath as mp
    B = basis_mp(50)
    return sum(mp.mpf(f.numerator) / f.denominator * b for f, b in zip(flat(x), B))


# γ_T, a root of P8 in the tower (coordinates over √5 converted to φ: a + b√5 = (a − b) + 2bφ); checked by the assert below
G5 = [Fr(-153, 232), Fr(-93, 232), Fr(11, 232), Fr(1, 232), Fr(-15, 232), Fr(-33, 232), Fr(-3, 58), Fr(1, 348)]
def from5(v):
    z = [(v[i] - v[i+1], 2 * v[i+1]) for i in range(0, 8, 2)]
    return ((z[0], z[1]), (z[2], z[3]))
GT = from5(G5)
P8 = [29, -144, 86, 387, -264, -396, 104, 153, 29]   # lowest degree first
_acc = tconst(0); _p = tconst(1)
for _cf in P8:
    _acc = tadd(_acc, tmul(tconst(_cf), _p)); _p = tmul(_p, GT)
assert all(v == 0 for v in flat(_acc)), "γ_T is not a root of P8"
POW = [tconst(1)]
for _ in range(7): POW.append(tmul(POW[-1], GT))


def toT(x):
    """an element of K (KE, x.co the coefficients of the powers of γ), a Fraction or an int → tower element"""
    if isinstance(x, (int, Fr)):
        return tconst(x)
    acc = tconst(0)
    for j, cj in enumerate(x.co):
        acc = tadd(acc, tmul(tconst(cj), POW[j]))
    assert abs(float(tval(acc)) - float(x)) < 1e-12 * max(1.0, abs(float(x)))
    return acc


def lean_T(v8):
    n = [int(x) for x in v8]
    return "⟨⟨⟨%d, %d⟩, ⟨%d, %d⟩⟩, ⟨⟨%d, %d⟩, ⟨%d, %d⟩⟩⟩" % tuple(n)


def kq(xs):
    """list of K elements → (common denominator D, list of integer tower elements (8 ints each))"""
    ts = [flat(toT(x)) for x in xs]
    D = lcm(*[f.denominator for t in ts for f in t])
    return D, [[int(f * D) for f in t] for t in ts]
