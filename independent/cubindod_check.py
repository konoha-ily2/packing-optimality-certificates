"""P1k step 1a: independent check of the equality s* = s0 for cubindod (two cubes in a regular dodecahedron, n=2).

Written only from the paper paper/p1/p1.tex (Sec. 2, 3, 4, 5.6-5.7, Appendix B, table tab:equality) and
the cubindod JSON files of the certificates (coefficients of P, field elements of the configuration, the list of boxes of the neighbourhood, the far record).
The existing checking code was not read. python-flint, mpmath and sympy are not used.

  (i)   upper bound: the equality configuration lies exactly inside the container (every inequality is 0 or negative), number of contacts
  (ii)  the value e_k of order 0 is exactly 0 as an element of the field, or has a sign
  (iii) acceptance of the neighbourhood of Lemma Q (rho0 = 1/4096, 24 boxes) by my own test
  (iv)  consistency of the constants (rho0, Sbar > C0 s0, P(s0) = 0, decimal expansion of s0)

Run: python -X utf8 cubindod_check.py   (from the independent/ directory)
"""
import gzip
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kfield import Field, sturm_seq, sign_changes, sign_changes_inf, peval_fr  # noqa: E402

DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates') + os.sep
T0 = time.time()
LOG = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


def load(name):
    p = DIR + name
    if not os.path.exists(p):   # f6_cubindod_poly.json is kept next to the scripts
        p = os.path.join(os.path.dirname(os.path.abspath(__file__)), name)
    with open(p, encoding='utf8') as fh:
        return json.load(fh)


# ====================================================================== 0. polynomial P and generator
say('== 0. polynomial P and generator s0')
mp = load('f6_cubindod_minpoly.json')
pp_ = load('f6_cubindod_poly.json')
P = [int(c) for c in mp['coeffs_low_to_high']]
assert [int(c) for c in pp_['coeffs_low_to_high']] == P, 'coefficients of minpoly and poly differ'
say('deg P =', len(P) - 1, ' monic =', P[-1] == 1, ' max number of digits of a coefficient =', max(len(str(abs(c))) for c in P))
I_LO, I_HI = Fr(9155, 10000), Fr(9156, 10000)
seq = sturm_seq(P)
n_real = sign_changes_inf(seq, plus=False) - sign_changes_inf(seq, plus=True)
n_in = sign_changes(seq, I_LO) - sign_changes(seq, I_HI)
n_above = sign_changes(seq, I_HI) - sign_changes_inf(seq, plus=True)
say('Sturm: number of real roots =', n_real, ' roots in [0.9155,0.9156] =', n_in, ' roots above 0.9156 =', n_above)
assert n_in == 1 and n_above == 0
assert peval_fr(P, I_LO) != 0 and peval_fr(P, I_HI) != 0
K = Field(P, I_LO, I_HI)
for _ in range(400):
    K.refine()
lo, hi = K.levels[-1]
say('interval of s0 (bisected down to 2^-400 or finer):', '%.25f' % float(lo), '..')
DEC = '0.9155438531793994491'
dl = Fr(DEC)
say('against the decimal 0.9155438531793994491... of the paper:', 'lo - dec =', float(lo - dl),
    '(agrees if 0 <= s0 - dec < 1e-19)', 0 <= lo - dl and hi - dl < Fr(1, 10 ** 19))
S0_DEC_OK = (0 <= lo - dl) and (hi - dl < Fr(1, 10 ** 19))

x = K.gen()
one = K.const(1)
zero = K.const(0)


def E(name):
    e = fld['elems'][name]
    return K.el(e['num_low_to_high'], e['den'])


fld = load('f6_cubindod_field.json')
a_, b_, c_ = E('a'), E('b'), E('c')
TT = [E('T0'), E('T1'), E('T2')]
r5 = E('r5')
assert K.is_zero(K.sub(K.mul(r5, r5), K.const(5))) and K.sign(r5) == 1
say('sqrt5 in K: r5^2 = 5 exactly, r5 > 0')
phi = K.scal(K.add(one, r5), Fr(1, 2))
phi2 = K.mul(phi, phi)
phi3 = K.mul(phi2, phi)
C0 = K.scal(phi3, Fr(1, 2))           # S = C0 s (scale of the dodecahedron tools, phi^3/2)
S0 = K.mul(C0, x)                       # target S0 = C0 s0
add, sub, mul, neg, scal, sgn = K.add, K.sub, K.mul, K.neg, K.scal, K.sign


def dot(u, v):
    r = zero
    for p, q in zip(u, v):
        r = add(r, mul(p, q))
    return r


def mv(M, v):
    return [dot(row, v) for row in M]


def qmat(q):
    """Unnormalised rotation matrix R(q) (the rotation times |q|^2)."""
    w, x1, y1, z1 = q
    ww, xx, yy, zz = mul(w, w), mul(x1, x1), mul(y1, y1), mul(z1, z1)
    xy, xz, yz = mul(x1, y1), mul(x1, z1), mul(y1, z1)
    wx, wy, wz = mul(w, x1), mul(w, y1), mul(w, z1)
    t2 = lambda u: scal(u, 2)
    return [[sub(add(ww, xx), add(yy, zz)), t2(sub(xy, wz)), t2(add(xz, wy))],
            [t2(add(xy, wz)), sub(add(ww, yy), add(xx, zz)), t2(sub(yz, wx))],
            [t2(sub(xz, wy)), t2(add(yz, wx)), sub(add(ww, zz), add(xx, yy))]]


# ====================================================================== 1. solids
say('== 1. solids (from the vertices of Sec. 2.1 of the paper)')
half = Fr(1, 2)
CUBE_V = [[K.const(s1 * half), K.const(s2 * half), K.const(s3 * half)]
          for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
CUBE_F = []                              # (normal, D)
for i in range(3):
    for s in (1, -1):
        n = [zero, zero, zero]
        n[i] = K.const(s)
        CUBE_F.append((n, K.const(half)))
DOD_V = [[scal(phi, s1 * half), scal(phi, s2 * half), scal(phi, s3 * half)]
         for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
base = lambda s1, s2: [zero, K.const(s1 * half), scal(phi2, s2 * half)]
for s1 in (1, -1):
    for s2 in (1, -1):
        v = base(s1, s2)
        for k in range(3):
            DOD_V.append([v[(i - k) % 3] for i in range(3)])
DOD_N = []
for s1 in (1, -1):
    for s2 in (1, -1):
        v = [zero, scal(phi, s1), K.const(s2)]
        for k in range(3):
            DOD_N.append([v[(i - k) % 3] for i in range(3)])
# Check: for each face normal the maximum over the vertices is phi^3/2, attained at exactly 5 vertices. Likewise for the cube.
for n in DOD_N:
    vals = [dot(n, v) for v in DOD_V]
    m = [sgn(sub(u, C0)) for u in vals]
    assert max(m) == 0 and m.count(0) == 5, 'check of the faces of the dodecahedron failed'
for n, D in CUBE_F:
    m = [sgn(sub(dot(n, v), D)) for v in CUBE_V]
    assert max(m) == 0 and m.count(0) == 4
say('dodecahedron: 20 vertices, 12 face normals (cyclic permutations of (0,+-phi,+-1)), on each face max = phi^3/2 is attained at 5 vertices, container sC = {c_g.x <= (phi^3/2) s}')
say('cube: 8 vertices, 6 faces, D = 1/2')

# ====================================================================== 2. upper bound
say('== 2. (i) upper bound: the equality configuration')
q_star = [one, a_, b_, c_]
Rq = qmat(q_star)
Nq = dot(q_star, q_star)


def rows_for(t):
    """Signs of the vertex x face inequalities N(c.x - S0) for one piece K' = R K + t and for the other piece -K'."""
    out = []
    for piece in (1, -1):
        for vi, v in enumerate(CUBE_V):
            Rv = mv(Rq, v)
            for gi, cg in enumerate(DOD_N):
                # x = piece*(Rv/N + t),  N (c.x - S0) = piece*(c.Rv + N c.t) - N S0
                val = sub(scal(add(dot(cg, Rv), mul(Nq, dot(cg, t))), piece), mul(Nq, S0))
                out.append((piece, vi, gi, sgn(val)))
    return out


best = None
for lab, fac in (('t = T', Fr(1)), ('t = T/2', Fr(1, 2))):
    t = [scal(u, fac) for u in TT]
    rr = rows_for(t)
    nz = sum(1 for r in rr if r[3] == 0)
    npos = sum(1 for r in rr if r[3] > 0)
    nneg = sum(1 for r in rr if r[3] < 0)
    say('  %s: %d inequalities, zero = %d, negative = %d, positive = %d' % (lab, len(rr), nz, nneg, npos))
    if npos == 0:
        best = (lab, t, rr)
assert best is not None, 'no translation that fits in the container was found'
lab, t_star, rr = best
say('translation taken:', lab)
contacts = sorted(set((r[1], r[2]) for r in rr if r[3] == 0 and r[0] == 1))
say('contacts (vertex of K\', face):', contacts, ' number =', len(contacts))
active_faces = sorted(set(g for _, g in contacts))
say('container faces touched:', active_faces, '(%d faces)' % len(active_faces))
sep = []
for fi, (n, D) in enumerate(CUBE_F):
    val = add(dot(mv(Rq, n), t_star), mul(Nq, D))
    sep.append(sgn(val))
say('signs of the separating rows N((R n_f).t + D) (per face):', sep)
SEP_F = [i for i, s_ in enumerate(sep) if s_ == 0]
assert len(SEP_F) == 1
SEP_F = SEP_F[0]
say('separating face n0 = face of the cube', SEP_F, ': the plane of that face contains the origin')
m_sep = mv(Rq, CUBE_F[SEP_F][0])
sv = [sgn(add(dot(m_sep, mv(Rq, v)), mul(Nq, dot(m_sep, t_star)))) for v in CUBE_V]
say('signs of the vertices of K\' on the separating plane:', sv, '(separates if <= 0; for -K\' the signs are reversed)')
assert max(sv) <= 0
say('(i) result: of the 192 inequalities %d are zero and %d are negative, number of contacts %d (per piece), separating row 0, separated by the plane -> s* <= s0'
    % (sum(1 for r in rr if r[3] == 0), sum(1 for r in rr if r[3] < 0), len(contacts)))
say('  time %.1f s' % (time.time() - T0))


exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "part_local.py"), encoding="utf8").read())

exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "part_boxes.py"), encoding="utf8").read())

import verdict  # noqa: E402
sys.exit(verdict.cubindod(RES))
