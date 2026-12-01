"""P1k step 2: independent check of the equality s* = s0 for tetintet (two regular tetrahedra in a regular tetrahedron, n=2).

Written only from the paper paper/p1/p1.tex (Sec. 3.4 T1-T4, the tetintet paragraph of Sec. 3.5, the tetintet term of Sec. 5.6, Sec. 5.7, Appendix A) and
d40x_local.json (header), d40x_local.leaves.jsonl.gz (the list of leaves), d40x_far.json (the numbers) of the certificates.
The existing checking code was not read. python-flint, mpmath and sympy are not used.

  (i)   upper bound: build the 2-piece configuration from the centres T_S (side A, the piece touching 4 faces) and T_C (side B, R = I); it fits exactly, separating plane
  (ii)  value of order 0: on the arc e_A(h) + e_B(h) = 0, a0 + a1 h = (e_A - e_B)/2, and e_c of the candidates used is 0 or positive at both ends of u
  (iii) the 28,946 leaves of the neighbourhood (7 centres) by my own test (e_c >= 0 at both ends, Lambda_c > 0 by Lemma lb)
  (iv)  constants (P(s0) = 0, decimal expansion of s0, r0, H_MAX, beta, the far numbers)

Coordinates (the tetintet paragraph of Sec. 3.5 of the paper): the piece is scaled by sqrt2 (vertices (1/2)(+-1,+-1,+-1) with an even number of negative signs), the container {b_f.x <= s/2}.
  F'(n,R;s) = max_v n.Rv + (1/4) sum_f (m~(n) - n.b_f) H'_f(R) - (s/2) m~(n),  S^(R) = sum_f H'_f(R) - 2s,
  n_A(h,k') = (1-h, 1-h-k', 1),  n_B = sigma n_A = (1-h, -(1-h-k'), 1),  kappa = a0 + a1 h + beta k' (subtract +kappa on side A and -kappa on side B).
Run: python -X utf8 tetintet_check.py   (from the independent/ directory)
"""
import gzip
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import comb, floor, ceil

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lfield import KX, root_count, kx_inv  # noqa: E402
from kfield import sturm_seq, sign_changes, peval_fr  # noqa: E402

GDIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates') + os.sep
T0 = time.time()


def say(*a):
    print(' '.join(str(x) for x in a), flush=True)


def load(name):
    with open(GDIR + name, encoding='utf8') as fh:
        return json.load(fh)


loc = load('d40x_local.json')
H = loc['header']

# ====================================================================== 0. the field
say('== 0. field: auxiliary generator g (f = header.Q5) and s0')
# header.Q5 is from the highest degree (read from the lowest degree there is no real root with s0(g) in the interval. Decided by checking numerically)
f = [int(c) for c in H['Q5']][::-1]
say('f =', f, '(lowest degree first. header.Q5 was read reversed), degree', len(f) - 1)
# separate the real roots of f by Sturm
seq = sturm_seq(f)
Bd = Fr(1 + max(abs(c) for c in f[:-1]), abs(f[-1])) + 1


def count(a, b):
    return sign_changes(seq, a) - sign_changes(seq, b)


ivs = []
stack = [(-Bd, Bd)]
while stack:
    a, b = stack.pop()
    n = count(a, b)
    if n == 0:
        continue
    if n == 1 and peval_fr(f, a) != 0 and peval_fr(f, b) != 0 and (peval_fr(f, a) > 0) != (peval_fr(f, b) > 0):
        ivs.append((a, b))
        continue
    m = (a + b) / 2
    if peval_fr(f, m) == 0:
        m += Fr(1, 10 ** 9)
    stack += [(a, m), (m, b)]
say('number of real roots of f:', len(ivs))


def el(K, coefs):
    c = [Fr(x) for x in coefs]
    den = 1
    for x in c:
        den = den * x.denominator // __import__('math').gcd(den, x.denominator)
    return K.from_x([int(x * den) for x in c], den)


S_LO, S_HI = Fr(19535, 10000), Fr(19536, 10000)
pick = []
for a, b in ivs:
    if a <= 0 <= b:
        continue
    K_ = KX(f, a, b) if a > 0 else None
    if K_ is None:
        continue
    s = el(K_, H['s0'])
    I = K_.ival(s, Fr(1, 2 ** 60))
    if S_LO <= I[0] and I[1] <= S_HI:
        pick.append((a, b))
say('roots g with s0(g) in [1.9535, 1.9536]:', len(pick), 'found', [(float(a), float(b)) for a, b in pick])
assert len(pick) == 1, 'needs a decision: the root of the generator is not fixed to one'
K = KX(f, *pick[0])
add, sub, mul, neg, scal, sgn = K.add, K.sub, K.mul, K.neg, K.scal, K.sign
zero, one = K.zero, K.one
s0 = el(K, H['s0'])
a0 = el(K, H['a0'])
a1 = el(K, H['a1'])
BETA = Fr(H['BETA'])
P = [19, 231, -1296, 2528, -2112, 576]       # table tab:algebraic
Ps = zero
for c in reversed(P):
    Ps = add(mul(Ps, s0), K.const(c))
n_real, n_in, n_above = root_count(P, S_LO, S_HI)
say('P = 576s^5-2112s^4+2528s^3-1296s^2+231s+19 (paper): P(s0) = 0 (exact): %s. Sturm: real roots %d, in [1.9535,1.9536] %d, above it %d'
    % (K.is_zero(Ps), n_real, n_in, n_above))
lo, hi = K.ival(s0, Fr(1, 2 ** 100))
DEC = Fr('1.9535642445615807029')
dec_ok = DEC <= lo and hi < DEC + Fr(1, 10 ** 19)
say('s0 ~ %.22f, agrees with the decimal 1.9535642445615807029... of the paper to 19 digits: %s' % (float(lo), dec_ok))

# ====================================================================== 1. solids and formulas
h2 = Fr(1, 2)
VT = [[h2, h2, h2], [h2, -h2, -h2], [-h2, h2, -h2], [-h2, -h2, h2]]       # the piece (scaled by sqrt2)
BF = [[-1, -1, -1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]]                    # container normals b_f
for fi, b in enumerate(BF):
    vals = [sum(b[i] * v[i] for i in range(3)) for v in VT]
    assert max(vals) == h2 and vals.count(h2) == 3


def qmat(q):
    w, x1, y1, z1 = q
    ww, xx, yy, zz = mul(w, w), mul(x1, x1), mul(y1, y1), mul(z1, z1)
    xy, xz, yz = mul(x1, y1), mul(x1, z1), mul(y1, z1)
    wx, wy, wz = mul(w, x1), mul(w, y1), mul(w, z1)
    t2 = lambda u: scal(u, 2)
    return [[sub(add(ww, xx), add(yy, zz)), t2(sub(xy, wz)), t2(add(xz, wy))],
            [t2(add(xy, wz)), sub(add(ww, yy), add(xx, zz)), t2(sub(yz, wx))],
            [t2(sub(xz, wy)), t2(add(yz, wx)), sub(add(ww, zz), add(xx, yy))]]


def dotc(u, v):  # u: list of rationals, v: list of elements of K
    r = zero
    for a, b in zip(u, v):
        if a:
            r = add(r, scal(b, a))
    return r


def mvr(M, v):   # M: matrix over K, v: vector of rationals
    return [dotc(v, row) for row in M]


centers = {c[0]: dict(side=c[1], kind=c[3], q=[el(K, x) for x in c[2]]) for c in H['centers']}


def Rnorm(q):
    N = add(add(mul(q[0], q[0]), mul(q[1], q[1])), add(mul(q[2], q[2]), mul(q[3], q[3])))
    Ni = kx_inv(K, N)
    return [[mul(e, Ni) for e in row] for row in qmat(q)]


def Fprime(n, R, s, side_kappa=None):
    """F'(n,R;s) (max by exact comparison). n is a triple of elements of K."""
    Rv = [mvr(R, v) for v in VT]
    top = None
    for x in Rv:
        val = add(add(mul(n[0], x[0]), mul(n[1], x[1])), mul(n[2], x[2]))
        top = val if top is None or sgn(sub(val, top)) > 0 else top
    b2 = BF[2]
    mt = add(add(scal(n[0], b2[0]), scal(n[1], b2[1])), scal(n[2], b2[2]))
    tot = top
    for fi, b in enumerate(BF):
        Hf = None
        for x in Rv:
            val = dotc(b, x)
            Hf = val if Hf is None or sgn(sub(val, Hf)) > 0 else Hf
        wf = sub(mt, add(add(scal(n[0], b[0]), scal(n[1], b[1])), scal(n[2], b[2])))
        tot = add(tot, scal(mul(wf, Hf), Fr(1, 4)))
    tot = sub(tot, mul(scal(s, Fr(1, 2)), mt))
    return tot


def HH(R):
    out = []
    Rv = [mvr(R, v) for v in VT]
    for b in BF:
        Hf = None
        for x in Rv:
            val = dotc(b, x)
            Hf = val if Hf is None or sgn(sub(val, Hf)) > 0 else Hf
        out.append(Hf)
    return out


def nA(h, k=Fr(0)):
    return [K.const(1 - h), K.const(1 - h - k), one]


def nB(h, k=Fr(0)):
    return [K.const(1 - h), K.const(-(1 - h - k)), one]


# ====================================================================== 2. (i) upper bound
say('== 1. (i) upper bound: the 2-piece configuration from T_S (side A) and T_C (side B)')
RA = Rnorm(centers['T_S']['q'])
RB = Rnorm(centers['T_C']['q'])
HA = HH(RA)
s1A = scal(add(add(HA[0], HA[1]), add(HA[2], HA[3])), Fr(1, 2))
say('difference of s1(R_A) = sum H\'_f / 2 and s0 (exact):', sgn(sub(s1A, s0)), '(if 0 it touches 4 faces)')
s1B = scal(add(add(*HH(RB)[:2]), add(*HH(RB)[2:])), Fr(1, 2))
say('sign of s1(R_B) - s0:', sgn(sub(s1B, s0)))
g0 = [[-1, 0, 0], [0, 1, 0], [0, 0, -1]]
R2 = [[K.const(g0[i][i]) if i == j else zero for j in range(3)] for i in range(3)]
R2 = [[dotc([g0[i][k] for k in range(3)], [RB[k][j] for k in range(3)]) for j in range(3)] for i in range(3)]  # g0^T R_B (g0 is an involution)


def solve3(A, bvec):
    """Solve A (rational 3x3) t = b (K) by Cramer."""
    det = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
           + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
    assert det != 0
    out = []
    for c in range(3):
        M = [[(bvec[i] if j == c else K.const(A[i][j])) for j in range(3)] for i in range(3)]
        d = add(add(mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1]))),
                    mul(M[0][1], sub(mul(M[1][2], M[2][0]), mul(M[1][0], M[2][2])))),
                mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0]))))
        out.append(scal(d, Fr(1, det)))
    return out


def tvertices(R):
    Hs = HH(R)
    beta = [sub(scal(s0, h2), Hs[fi]) for fi in range(4)]
    out = []
    for j in range(4):
        idx = [i for i in range(4) if i != j]
        out.append(solve3([BF[i] for i in idx], [beta[i] for i in idx]))
    return out, beta


UPRES = {}
for hh in (Fr(1, 100), Fr(1, 10), Fr(1, 4)):
    n = nA(hh)
    # piece 1: T(R_A, s0) is a single point (s1 = s0)
    tv1, beta1 = tvertices(RA)
    t1 = tv1[0]
    one_pt = all(all(sgn(sub(tv1[j][i], t1[i])) == 0 for i in range(3)) for j in range(4))
    # piece 2: R2 = g0^T R_B, the vertex that minimises (-n).t
    tv2, beta2 = tvertices(R2)
    best = None
    for t in tv2:
        val = neg(add(add(mul(n[0], t[0]), mul(n[1], t[1])), mul(n[2], t[2])))
        if best is None or sgn(sub(val, best[0])) < 0:
            best = (val, t)
    t2 = best[1]
    rows = []
    for R, t in ((RA, t1), (R2, t2)):
        for v in VT:
            x = [add(c, t[i]) for i, c in enumerate(mvr(R, v))]
            for b in BF:
                rows.append(sgn(sub(dotc(b, x), scal(s0, h2))))
    top1 = max_low = None
    hts1 = []
    hts2 = []
    for v in VT:
        x1 = [add(c, t1[i]) for i, c in enumerate(mvr(RA, v))]
        x2 = [add(c, t2[i]) for i, c in enumerate(mvr(R2, v))]
        hts1.append(add(add(mul(n[0], x1[0]), mul(n[1], x1[1])), mul(n[2], x1[2])))
        hts2.append(add(add(mul(n[0], x2[0]), mul(n[1], x2[1])), mul(n[2], x2[2])))
    mx1 = hts1[0]
    for v in hts1[1:]:
        mx1 = v if sgn(sub(v, mx1)) > 0 else mx1
    mn2 = hts2[0]
    for v in hts2[1:]:
        mn2 = v if sgn(sub(v, mn2)) < 0 else mn2
    gap = sgn(sub(mn2, mx1))
    Fsum = sgn(add(Fprime(n, RA, s0), Fprime(nB(hh), RB, s0)))
    UPRES[str(hh)] = dict(zero=rows.count(0), neg=rows.count(-1), pos=rows.count(1), gap=gap, Fsum=Fsum, one=one_pt)
    say('  n = n_A(%s, 0): T(R_A,s0) is a single point: %s, of the 32 inequalities zero = %d, negative = %d, positive = %d, sign of min_{K2} n.x - max_{K1} n.x %d, sign of F\'(n,R_A)+F\'(sigma n,R_B) %d'
        % (hh, one_pt, rows.count(0), rows.count(-1), rows.count(1), gap, Fsum))
say('  time %.1f s' % (time.time() - T0))

# ====================================================================== 3. (ii) value of order 0 on the arc
say('== 2. (ii) value of order 0 on the arc and kappa')
ok_arc = True
arc = []
for hh in [Fr(i, 32) for i in range(0, 13)]:
    eA = Fprime(nA(hh), RA, s0)
    eB = Fprime(nB(hh), RB, s0)
    kap = add(a0, scal(a1, hh))
    s_sum = sgn(add(eA, eB))
    s_half = sgn(sub(scal(sub(eA, eB), h2), kap))
    arc.append((hh, s_sum, s_half))
say('  for h = 0, 1/32, ..., 3/8, (sign of e_A + e_B, sign of (e_A - e_B)/2 - (a0 + a1 h)):',
    ', '.join('%s:(%+d,%+d)' % (hh, a, b) for hh, a, b in arc))
say('  (e_A, e_B are the values of order 0 at the true max. The range where the sign stays 0 is the arc of minimum points. Outside it e_A + e_B > 0)')
say('')
# ====================================================================== 4. polynomials of the candidates (5 variables h, k\', p1, p2, p3, coefficients in K)
Z5 = (0, 0, 0, 0, 0)


def padd(A, B):
    C = dict(A)
    for m, v in B.items():
        C[m] = add(C[m], v) if m in C else v
    return C


def pmul(A, B):
    C = {}
    for m1, v1 in A.items():
        for m2, v2 in B.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            p_ = mul(v1, v2)
            C[m] = add(C[m], p_) if m in C else p_
    return C


def pscal(A, c):
    return {m: mul(v, c) for m, v in A.items()}


def prs(A, q):
    return {m: scal(v, q) for m, v in A.items()}


def mono(i):
    e = [0] * 5
    e[i] = 1
    return tuple(e)


POLY = {}


def qpoly(qc):
    """Q = q_c (x) (1, p), p = (p1, p2, p3) are variables 2, 3, 4."""
    w1, x1, y1, z1 = [{Z5: c} for c in qc]
    w2 = {Z5: one}
    x2, y2, z2 = [{mono(2 + i): one} for i in range(3)]

    def m_(A, B):
        return pmul(A, B)

    def s_(A, B):
        return padd(A, prs(B, -1))
    return [s_(s_(s_(m_(w1, w2), m_(x1, x2)), m_(y1, y2)), m_(z1, z2)),
            padd(padd(m_(w1, x2), m_(x1, w2)), s_(m_(y1, z2), m_(z1, y2))),
            padd(padd(m_(w1, y2), m_(y1, w2)), s_(m_(z1, x2), m_(x1, z2))),
            padd(padd(m_(w1, z2), m_(z1, w2)), s_(m_(x1, y2), m_(y1, x2)))]


def rq_poly(Q):
    qq = {}
    for i in range(4):
        for j in range(i, 4):
            qq[(i, j)] = pmul(Q[i], Q[j])
    g = lambda i, j: qq[(min(i, j), max(i, j))]
    L_ = lambda terms: __import__('functools').reduce(padd, [prs(P_, c) for c, P_ in terms], {})
    RQ = [[L_([(1, g(0, 0)), (1, g(1, 1)), (-1, g(2, 2)), (-1, g(3, 3))]), L_([(2, g(1, 2)), (-2, g(0, 3))]),
           L_([(2, g(1, 3)), (2, g(0, 2))])],
          [L_([(2, g(1, 2)), (2, g(0, 3))]), L_([(1, g(0, 0)), (-1, g(1, 1)), (1, g(2, 2)), (-1, g(3, 3))]),
           L_([(2, g(2, 3)), (-2, g(0, 1))])],
          [L_([(2, g(1, 3)), (-2, g(0, 2))]), L_([(2, g(2, 3)), (2, g(0, 1))]),
           L_([(1, g(0, 0)), (-1, g(1, 1)), (-1, g(2, 2)), (1, g(3, 3))])]]
    NQ = L_([(1, g(i, i)) for i in range(4)])
    return RQ, NQ


CACHE_RQ = {}


def cand_poly(cname, cand):
    key = (cname, json.dumps(cand))
    if key in POLY:
        return POLY[key]
    c = centers[cname]
    if cname not in CACHE_RQ:
        CACHE_RQ[cname] = rq_poly(qpoly(c['q']))
    RQ, NQ = CACHE_RQ[cname]
    typ, mu, v0, vf = cand
    side = c['side']
    hP = {mono(0): one}
    kP = {mono(1): one}
    # n = (1-h, ±(1-h-k), 1)
    n0 = padd({Z5: one}, prs(hP, -1))
    n1 = padd(padd({Z5: one}, prs(hP, -1)), prs(kP, -1))
    if side == 'B':
        n1 = prs(n1, -1)
    n = [n0, n1, {Z5: one}]

    def Rv(vi):
        v = VT[vi]
        return [padd(padd(prs(RQ[i][0], v[0]), prs(RQ[i][1], v[1])), prs(RQ[i][2], v[2])) for i in range(3)]

    def dotP(u, w):      # u: triple of polynomials, w: triple of polynomials
        return padd(padd(pmul(u[0], w[0]), pmul(u[1], w[1])), pmul(u[2], w[2]))

    def bdot(b, w):
        return padd(padd(prs(w[0], b[0]), prs(w[1], b[1])), prs(w[2], b[2]))
    mt = bdot(BF[2], n)                       # m̃(n) = n·b2
    P_ = dotP(n, Rv(v0))
    for fi, b in enumerate(BF):
        wf = padd(mt, prs(bdot(b, n), -1))
        if fi == 2:
            continue                         # w_2 = 0
        P_ = padd(P_, prs(pmul(wf, bdot(b, Rv(vf[fi]))), Fr(1, 4)))
    P_ = padd(P_, pscal(pmul(mt, NQ), neg(scal(s0, h2))))
    kap = padd(padd({Z5: a0}, pscal(hP, a1)), prs(kP, BETA))
    P_ = padd(P_, prs(pmul(kap, NQ), -1 if side == 'A' else 1))
    if typ == 'M':
        Sc = {}
        for fi, b in enumerate(BF):
            Sc = padd(Sc, bdot(b, Rv(vf[fi])))
        Sc = padd(Sc, pscal(NQ, neg(scal(s0, 2))))
        P_ = padd(P_, prs(Sc, Fr(mu, 4)))
    POLY[key] = P_
    return P_


# ====================================================================== 5. (iii) leaves
say('== 3. (iii) leaves of the neighbourhood (e_c >= 0 at both ends of u, Lambda_c > 0 by Lemma lb)')
BITS = 160
SC = 2 ** BITS


def oround(I):
    return (Fr(floor(I[0] * SC), SC), Fr(ceil(I[1] * SC), SC))


IVAL = {}


def poly_I(key, P_):
    if key not in IVAL:
        IVAL[key] = {m: oround(K.ival(v, Fr(1, 2 ** (BITS + 8)))) for m, v in P_.items()}
    return IVAL[key]


def lb_affine(terms, box):
    """terms: {(6 exponents): interval}, box: [lo, hi] of the 6 variables. Rewrite each variable as m + r u (u in [-1,1]) and apply Lemma lb."""
    mr = [((a + b) / 2, (b - a) / 2) for a, b in box]
    acc = {}
    for e, (clo, chi) in terms.items():
        parts = [[(Fr(1), ())]]
        exps = []
        for i, k in enumerate(e):
            if k == 0:
                continue
            m, r = mr[i]
            exps.append([(comb(k, j) * m ** (k - j) * r ** j, (i, j)) for j in range(k + 1) if (r != 0 or j == 0)])
        combos = [(Fr(1), [0] * 6)]
        for lst in exps:
            nxt = []
            for c, ee in combos:
                for c2, (i, j) in lst:
                    if c2 == 0:
                        continue
                    e2 = list(ee)
                    e2[i] += j
                    nxt.append((c * c2, e2))
            combos = nxt
        for c, ee in combos:
            key = tuple(ee)
            lo_, hi_ = (clo * c, chi * c) if c > 0 else (chi * c, clo * c)
            if key in acc:
                acc[key] = (acc[key][0] + lo_, acc[key][1] + hi_)
            else:
                acc[key] = (lo_, hi_)
    tot = Fr(0)
    for key, (lo_, hi_) in acc.items():
        if not any(key):
            tot += lo_
        elif all(x % 2 == 0 for x in key):
            tot += min(Fr(0), lo_)
        else:
            tot -= max(abs(lo_), abs(hi_))
    return tot


def leaf_ok(cname, lo_, hi_, cand):
    c = centers[cname]
    P_ = cand_poly(cname, cand)
    key = (cname, json.dumps(cand))
    PI = poly_I(key, P_)
    box = list(zip(lo_, hi_))
    if c['kind'] == 'tube':
        # order of the variables: (u, r, k^', p^1, p^2, p^3). h = u, k' = r k^', p = r p^
        ua, ub = box[0]
        # e_c(u) = P(h=u, zeta=0): the terms in h only
        for u in (ua, ub):
            e = zero
            for m, v in P_.items():
                if m[1:] == (0, 0, 0, 0):
                    e = add(e, scal(v, u ** m[0]))
            if sgn(e) < 0:
                return False, 'e<0'
        terms = {}
        for m, I in PI.items():
            dz = m[1] + m[2] + m[3] + m[4]
            if dz == 0:
                continue
            e6 = (m[0], dz - 1, m[1], m[2], m[3], m[4])
            terms[e6] = I
    else:
        # point: (r, h^, k^', p^1, p^2, p^3). zeta = (h, k', p) = r zeta^
        e = P_.get(Z5, zero)
        if sgn(e) < 0:
            return False, 'e<0'
        terms = {}
        for m, I in PI.items():
            dz = sum(m)
            if dz == 0:
                continue
            terms[(dz - 1,) + m] = I
    lb = lb_affine(terms, box)
    return lb > 0, lb


# covering (guillotine: a tree split at midpoints)
def guillotine(boxes, root, depth=0):
    if len(boxes) == 1 and boxes[0] == root:
        return True
    if not boxes:
        return False
    for i in range(len(root)):
        a, b = root[i]
        if a == b:
            continue
        m = (a + b) / 2
        L_ = [bx for bx in boxes if bx[i][1] <= m]
        R_ = [bx for bx in boxes if bx[i][0] >= m]
        if len(L_) + len(R_) == len(boxes) and L_ and R_:
            rl = list(root)
            rl[i] = (a, m)
            rr = list(root)
            rr[i] = (m, b)
            return guillotine(L_, tuple(rl), depth + 1) and guillotine(R_, tuple(rr), depth + 1)
    return False


leaves = []
with gzip.open(GDIR + 'd40x_local.leaves.jsonl.gz', 'rt', encoding='utf8') as g:
    hdr = json.loads(next(g))
    for line in g:
        r = json.loads(line)
        leaves.append((r['c'], [Fr(x) for x in r['lo']], [Fr(x) for x in r['hi']], r['cand']))
say('number of leaves:', len(leaves), '(table tab:equality of the paper: 28,946)')
LIMIT = int(os.environ.get('P1K_LIMIT', '0'))
if LIMIT:
    import random
    random.seed(1)
    say('trial run: only %d leaves (the check of the covering is for all)' % LIMIT)

# covering
R0 = Fr(H['R0'])
HMAX = Fr(H['H_MAX'])
cov_ok = True
for cname, c in centers.items():
    mine = [(tuple(zip(lo_, hi_))) for cn, lo_, hi_, _ in leaves if cn == cname]
    if c['kind'] == 'tube':
        zcoords = [2, 3, 4, 5]
        base = [(Fr(0), HMAX), (Fr(0), R0)]
        dom = {2: (Fr(0), Fr(1)), 3: (Fr(-1), Fr(1)), 4: (Fr(-1), Fr(1)), 5: (Fr(-1), Fr(1))}
        faces = [(2, Fr(1))] + [(i, s) for i in (3, 4, 5) for s in (Fr(-1), Fr(1))]
    else:
        base = [(Fr(0), R0)]
        dom = {1: (Fr(0), Fr(1)), 2: (Fr(0), Fr(1)), 3: (Fr(-1), Fr(1)), 4: (Fr(-1), Fr(1)), 5: (Fr(-1), Fr(1))}
        faces = [(1, Fr(1)), (2, Fr(1))] + [(i, s) for i in (3, 4, 5) for s in (Fr(-1), Fr(1))]
    used = 0
    for (i, s) in faces:
        fb = [bx for bx in mine if bx[i] == (s, s)]
        root = list(base) + [dom[j] if j != i else (s, s) for j in sorted(dom)]
        ok = guillotine(fb, tuple(root))
        used += len(fb)
        cov_ok &= ok
    cov_ok &= used == len(mine)
    say('  %s (%s, side %s): leaves %d, cover each face as the leaves of the tree split at midpoints: %s' % (cname, c['kind'], c['side'], len(mine), cov_ok))
say('covering (all 7 centres):', cov_ok)

n_ok = 0
per = {}
fails = []
tb = time.time()
for i, (cname, lo_, hi_, cand) in enumerate(leaves if not LIMIT else random.sample(leaves, LIMIT)):
    ok, info = leaf_ok(cname, lo_, hi_, cand)
    per.setdefault(cname, [0, 0])
    per[cname][1] += 1
    per[cname][0] += ok
    n_ok += ok
    if not ok and len(fails) < 20:
        fails.append((i, cname, cand, info))
        say('  leaf not accepted %d %s %s: %s' % (i, cname, cand, info if isinstance(info, str) else '%.3e' % float(info)))
    if i % 2000 == 1999:
        say('  ... %d leaves, accepted %d, %.0f s (%d polynomials)' % (i + 1, n_ok, time.time() - tb, len(POLY)))
say('(iii) result: accepted %d / %d leaves, %.0f s' % (n_ok, sum(v[1] for v in per.values()), time.time() - tb))
for cname in centers:
    if cname in per:
        say('  %s: %d / %d (leaves %d of the header)' % (cname, per[cname][0], per[cname][1], loc['centers'][cname]['leaves']))

# control: make the target s0 + 2^-100 (replace s0 of P_c), on some of the leaves of the centres
say('== 4. control: replace s0 by s0 +- 2^-100 (400 leaves with lower end 0 of u and lower end 0 of r)')
s0_save = s0
CTRL = {}
sample = [x for x in leaves if x[1][1 if centers[x[0]]['kind'] == 'tube' else 0] == 0][:400]
for lab, d in (('+2^-100', Fr(1, 2 ** 100)), ('-2^-100', Fr(-1, 2 ** 100))):
    s0 = add(s0_save, K.const(d))
    POLY.clear()
    IVAL.clear()
    acc_n = sum(1 for cname, lo_, hi_, cand in sample if leaf_ok(cname, lo_, hi_, cand)[0])
    say('  s0 %s: accepted %d / %d' % (lab, acc_n, len(sample)))
    CTRL[lab] = (acc_n, len(sample))
s0 = s0_save

# ====================================================================== 6. (iv) constants
say('== 5. (iv) constants')
far = load('d40x_far.json')
say('far: evaluated %d, A %d, D %d, L %d (table tab:equality: 3,780,122, 154,697, 72,810, 268)'
    % (far['evaluated'], far['leaves']['A'], far['leaves']['D'], far['leaves']['L']))
say('r0 = %s (Appendix A: 1/32), H_MAX = %s (Sec. 5.6: h in [0, 3/8]), beta = %s (Appendix A: -25/32)' % (H['R0'], H['H_MAX'], H['BETA']))
try:
    import psutil
    say('peak working memory: %.0f MB' % (psutil.Process().memory_info().peak_wset / 2 ** 20))
except Exception as ex:  # noqa: BLE001
    say('no memory measurement:', ex)
say('total time %.1f s' % (time.time() - T0))

# ====================================================================== final verdict (added in v1.1.0, see verdict.py)
import verdict  # noqa: E402
RES = dict(limit=LIMIT, P_s0=K.is_zero(Ps), n_in=n_in, n_above=n_above, dec=dec_ok,
           s1A_sign=sgn(sub(s1A, s0)), up=UPRES, arc=arc, cover=cov_ok,
           n_leaves=len(leaves), n_checked=sum(v[1] for v in per.values()), n_ok=n_ok,
           per={c: (per.get(c, [0, 0])[0], per.get(c, [0, 0])[1], loc['centers'][c]['leaves']) for c in centers},
           ctrl=CTRL, far=(far['evaluated'], far['leaves']['A'], far['leaves']['D'], far['leaves']['L']),
           R0=H['R0'], H_MAX=H['H_MAX'], BETA=H['BETA'])
sys.exit(verdict.tetintet(RES))
