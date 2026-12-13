"""A14 stage 3: write the K side of icoinico (the 4 candidates with Φ_k(p*) = 0, gradZero with real weights for 2 pairs x 3 axes, and the signs of the boxes for p* and S₀ and of the weights) in the form of
A12.KTab, KGradW and KSideB. A copy of gen_kz_doddod.py (the integer arithmetic, table and sign parts use the same formulas).

Differences:
- The field elements are elements of the ring Q[x, r, y]/(r² − 5, y² − D) from f6_icoinico_field3.json (polynomials without reduction mod f, no inverses). Here we
  convert them to elements of K = Q[x]/(f): √5 = −A/B mod f (A + √5 B is the factor of f over Q(√5), and the inverse of B comes from flint xgcd), and polynomials are taken mod f.
  Then we convert to the integer vector in the basis of γ = l·s₀ (K = ℤ[γ]/(g) in Lean).
- The quaternion is homogeneous, (q0, q1, q2, q3) (elements of L). The generators W and U are components of q·conj(q̂).
- S₀ = C0·s₀ = (3 + √5)γ/(4l), so s0n = ((3k + r₅)·x) ++ 0 and the value is 4kl·S₀ (s₂ = 4kl).
- Weights: w*_{j,k} = n_{j,k}/d_j for pair j of W (d_j is common to the pair). We do not take inverses: ω_{j,k} = 2^NEXP·n_{j,k}, the scale is mL_j = d_j
  (an element of L, made positive), and wR = val(ω)/val(mL). The sign check is KSideB.wsgB (a single Bool).
- NEXP and ETA are read from icoico_near_consts.json (the same values as in the near-region generator). XS is checked against IcoIcoNearS.lean.
- The gradZero check is split into terms per candidate (12/08, design section 23.5): a single gradZeroTW exceeded the runner limit of 14 GB, so
  the term ω·(s₂·tEval(∂F) − S₀'·tEval(∂G)) is written into E of IcoIcoKGP{pair}{axis}{index}.lean (checked against A12/KGradWS.gtermW), and
  IcoIcoKG{pair}{axis}.lean gets gz from the 3 terms and the zero check of their sum (KGradWS.gradZeroTW_of_terms3).
- Files with unchanged content are not rewritten (wr).
- Bridge (light item 1 of A14r): the relation Pf[i]·lead = f0[i]·l^(d−i) between the polynomial f0 of the paper (f6_icoinico_poly) and Pf is added to the Lean check.

The coefficients of F0P and GP are the output of a preliminary #eval (F0S and GS in pp/logs/a14_ico_dump.out; for dodindod they were the same polynomials as F0P and GP.
If they differ, the eZeroT check in Lean simply fails).
Usage: python -X utf8 lean/tools/a12/gen_kz_icoico.py [--dry] [--bits B]
"""
import ast, json, re, sys, time
from fractions import Fraction as Fr
from math import gcd
from functools import reduce
from pathlib import Path
import mpmath as mp
from flint import fmpq_poly

ROOT = Path(__file__).resolve().parents[3]
GO = ROOT / 'pp' / 'global_opt'
OUT = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test'
CH = 3
DRY = '--dry' in sys.argv
T0 = time.time()


def js(e):
    return ast.literal_eval(e) if isinstance(e, str) else e


fld = json.load(open(GO / 'f6' / 'f6_icoinico_field3.json', encoding='utf8'))
pj = json.load(open(GO / 'f6' / 'f6_icoinico_poly.json', encoding='utf8'))
loc = json.load(open(GO / 'f6' / 'f6_icoinico_local.json', encoding='utf8'))
cons = json.load(open(ROOT / 'lean' / 'tools' / 'a12' / 'icoico_near_consts.json', encoding='utf8'))
NEXP, ETA = cons['NEXP'], cons['ETA']
P0 = [int(c) for c in js(pj['coeffs_low_to_high'])]
d = len(P0) - 1
assert d == 48
lead = P0[-1]
assert lead > 0


def small_factor(n, bound=10 ** 6):
    fs, p = {}, 2
    while p <= bound and p * p <= n:
        while n % p == 0:
            fs[p] = fs.get(p, 0) + 1; n //= p
        p += 1 if p == 2 else 2
    if n > 1 and n < bound * bound:
        fs[n] = fs.get(n, 0) + 1; n = 1
    return fs, n



lf, rest = small_factor(lead)
assert rest == 1, rest


def vp(n, p):
    if n == 0: return 10 ** 9
    k = 0
    while n % p == 0: n //= p; k += 1
    return k



lK = 1
for p, e in lf.items():
    ep = 0
    while not all(vp(P0[i], p) + (d - i) * ep >= e for i in range(d + 1)): ep += 1
    lK *= p ** ep
assert all((P0[i] * lK ** (d - i)) % lead == 0 for i in range(d + 1))
for p in lf:   # smallest
    if lK % p == 0: assert not all((P0[i] * (lK // p) ** (d - i)) % lead == 0 for i in range(d + 1))
Pf = [P0[i] * lK ** (d - i) // lead for i in range(d + 1)]
assert Pf[-1] == 1
print('l =', lK, ' lead', lead, lf, ' max digits of monic coefficients', max(len(str(abs(c))) for c in Pf))
QH = [int(c) for c in js(json.load(open(GO / 'd44_rhat.json', encoding='utf8'))['icoinico']['q_num'])]


# ---- Integer arithmetic as in Lean
def upAdd(a, b):
    n = max(len(a), len(b)); a = a + [0] * (n - len(a)); b = b + [0] * (n - len(b))
    return [x + y for x, y in zip(a, b)]
def upSmul(c, a): return [c * x for x in a]
def upMul(a, b):
    out = []
    for i in range(len(a) - 1, -1, -1):
        out = upAdd(upSmul(a[i], b), [0] + out)
    return out
def upSubTop(f, a):
    dd = len(f) - 1
    if len(a) <= dd: return a
    c = a[-1] if a else 0
    k = len(a) - 1 - dd
    s = upAdd(a, [0] * k + upSmul(-c, f))
    return s[:-1] if s[-1] == 0 else s
def upModMonic(f, a):
    for _ in range(len(a)): a = upSubTop(f, a)
    return a
def upPad(n, a): return a + [0] * (n - len(a))
def kMul(a, b): return upPad(d, upModMonic(Pf, upMul(a, b)))
def fadd(a, b): return [x + y for x, y in zip(a, b)]
def fsmul(c, a): return [c * x for x in a]


ONE = upPad(d, [1])
XG = upPad(d, [0, 1])
ZERO = [0] * d



# ---- Convert elements of field3 to elements of K = Q[x]/(f) (flint). √5 = −A/B mod f
FX = fmpq_poly(P0)


def qp(e):
    return fmpq_poly([int(c) for c in e['num_low_to_high']], int(e['den']))


A5, B5 = qp(fld['sqrt5_factor']['A']), qp(fld['sqrt5_factor']['B'])
_g, _s, _t = B5.xgcd(FX)
assert _g.degree() == 0
R5X = (-A5 * (_s / _g)) % FX
assert (R5X * R5X - 5) % FX == 0 and (B5 * R5X + A5) % FX == 0


def kx(e):
    """(u, ur5) -> element of K (polynomial in x, degree < 48)"""
    return (qp(e[0]) + R5X * qp(e[1])) % FX


def toGx(p):
    """An element of K (fmpq_poly, x = γ/l) -> (integer vector in the basis of γ, denominator)."""
    cs = [Fr(int(c.p), int(c.q)) / lK ** i for i, c in enumerate(p.coeffs())]
    cs += [Fr(0)] * (d - len(cs))
    assert len(cs) == d
    dn = reduce(lambda a, b: a * b // gcd(a, b), [c.denominator for c in cs], 1)
    return [int(c * dn) for c in cs], dn


# ---- D': D·(s t)² = Dvec·t (Ddn = s²·t)
Dvec, Ddn = toGx(kx((fld['D']['a'], fld['D']['r5'])))
df, drest = small_factor(Ddn)
ssq = 1
for p, e in df.items(): ssq *= p ** (e // 2)
tD = Ddn // (ssq * ssq)
DP = fsmul(tD, Dvec)          # D' (integer vector over K), √D' = y·ssq·tD
YS = ssq * tD
print('digits of the D denominator', len(str(Ddn)), ' digits of the remainder t after removing squares', len(str(tD)), ' digits of the remaining prime factors', len(str(drest)),
      ' max digits of D\' coefficients', max(len(str(abs(c))) for c in DP))


def lmul(a, b):  # A12.lmul Pf DP
    u1, v1, u2, v2 = a[:d], a[d:], b[:d], b[d:]
    return fadd(kMul(u1, u2), kMul(DP, kMul(v1, v2))) + fadd(kMul(u1, v2), kMul(u2, v1))



def toL(e):
    """A ring element (u + r·ur5) + y·(v + r·vr5) -> (integer vector U ++ V (value U + V·y'), denominator)."""
    (un, ud), (vn, vd) = toGx(kx((e['u'], e['ur5']))), toGx(kx((e['v'], e['vr5'])))
    vd *= YS
    den = ud * vd // gcd(ud, vd)
    vec = fsmul(den // ud, un) + fsmul(den // vd, vn)
    g = reduce(gcd, [abs(x) for x in vec] + [den])
    return [x // g for x in vec], den // g


def common(els):
    den = reduce(lambda a, b: a * b // gcd(a, b), [dn for _, dn in els])
    return [fsmul(den // dn, v) for v, dn in els], den



Qs, qden = common([toL(fld['elems'][n]) for n in ('q0', 'q1', 'q2', 'q3')])
h0, h1, h2, h3 = QH[0], -QH[1], -QH[2], -QH[3]
w1, x1, y1, z1 = Qs
lin = lambda *ts: [sum(c * v[i] for c, v in ts) for i in range(2 * d)]
W = lin((h0, w1), (-h1, x1), (-h2, y1), (-h3, z1))
U0 = lin((h1, w1), (h0, x1), (h3, y1), (-h2, z1))
U1 = lin((h2, w1), (h0, y1), (h1, z1), (-h3, x1))
U2 = lin((h3, w1), (h0, z1), (h2, x1), (-h1, y1))
g0 = reduce(gcd, [abs(x) for v in (W, U0, U1, U2) for x in v])
W, U0, U1, U2 = [[x // g0 for x in v] for v in (W, U0, U1, U2)]
print('max digits of generator coefficients', max(len(str(abs(x))) for v in (W, U0, U1, U2) for x in v))

# r₅
R5, kR = toGx(R5X)           # value R5(γ)/kR = √5 -> R5(γ) = kR·√5
assert kMul(R5, R5) == fsmul(5 * kR * kR, ONE)
print('digits of k (multiplier of r₅)', len(str(kR)), ' max digits of r₅ coefficients', max(len(str(abs(c))) for c in R5))

# ---- Numerical values (γ from the midpoint of the interval of field3)
mp.mp.dps = 12000
_m = (Fr(fld['lo']) + Fr(fld['hi'])) / 2
gam = mp.mpf(_m.numerator) / mp.mpf(_m.denominator) * lK
assert abs(sum(mp.mpf(c) * gam ** i for i, c in enumerate(Pf))) < mp.mpf(10) ** -4000 * mp.mpf(lK) ** d
kval = lambda c: sum(mp.mpf(x) * gam ** i for i, x in enumerate(c))
yP = mp.sqrt(kval(DP))
lval = lambda c: kval(c[:d]) + yP * kval(c[d:])
assert kval(DP) > 0
assert abs(kval(R5) - kR * mp.sqrt(5)) < mp.mpf(10) ** -2000 * kR
if lval(W) < 0:
    W, U0, U1, U2 = [fsmul(-1, v) for v in (W, U0, U1, U2)]
pst = [lval(U) / lval(W) for U in (U0, U1, U2)]
for i in range(3):
    assert abs(pst[i] - mp.mpf(cons['pstar_500'][i])) < mp.mpf(10) ** (-450), (i, mp.nstr(pst[i], 20))
print('p* agrees with the value in icoico_near_consts.json to 450 digits, W ≈', mp.nstr(lval(W), 8))

GENS = [U0, U1, U2, W, R5 + ZERO]
ONEL = ONE + ZERO
ZEROL = ZERO + ZERO
CA, CB_, CD = 3, 1, 4          # S₀ = (CA + CB_·√5)/CD · s₀
assert cons['C0'] == [str(Fr(CA, CD)), str(Fr(CB_, CD))]
S0N = kMul(fadd(fsmul(CA * kR, ONE), fsmul(CB_, R5)), XG) + ZERO
s2 = CD * kR * lK
assert abs(lval(S0N) / s2 - mp.mpf(cons['S0_500'])) < mp.mpf(10) ** -450

# <<TABLE
# ---- Table
t1 = time.time()
rows = [([0, 0, 0, 0, 0], 0, 0, ONEL)]
idx = {(0, 0, 0, 0, 0): 0}
for t in range(1, 5):
    vs = sorted({(a, b, c, t - a - b - c, 0) for a in range(t + 1) for b in range(t + 1 - a) for c in range(t + 1 - a - b)}, reverse=True)
    for v in vs:
        g = next(i for i in range(4) if v[i] > 0)
        par = list(v); par[g] -= 1
        j = idx[tuple(par)]
        rows.append((list(v), j, g, lmul(rows[j][3], GENS[g])))
        idx[tuple(v)] = len(rows) - 1
for v in [k for k in list(idx) if sum(k[:4]) == 4]:
    j = idx[v]
    v2 = list(v); v2[4] = 1
    rows.append((v2, j, 4, lmul(rows[j][3], GENS[4])))
    idx[tuple(v2)] = len(rows) - 1
print('table rows', len(rows), ' max digits', max(len(str(abs(x))) for r in rows for x in r[3]),
      ' total characters', sum(len(str(x)) + 2 for r in rows for x in r[3]), f'(Python: {time.time() - t1:.1f} s)')
ROWOF = {tuple(r[0]): r[3] for r in rows}


def tEval(p, k, dd=4):
    z = list(ZEROL)
    for m, c in reversed(p):
        assert sum(m) <= dd
        t0 = ROWOF[tuple(m + [dd - sum(m), 0])]; t1_ = ROWOF[tuple(m + [dd - sum(m), 1])]
        c0 = c[0] if c else 0; c1 = c[1] if len(c) > 1 else 0
        z = fadd(z, fadd(fsmul(k * c0, t0), fsmul(c1, t1_)))
    return z


def pder(i, p):
    out = []
    for m, c in p:
        if m[i] == 0: continue
        m2 = list(m); m2[i] -= 1
        out.append((m2, fsmul(m[i], c)))
    return out


# TABLE>>

dump = (ROOT / 'pp' / 'logs' / 'a14_ico_dump.out').read_text(encoding='utf8').lstrip('﻿')
blocks, cur = [], ''
for ln in dump.splitlines():
    if (ln.startswith('(') or ln.startswith('[')) and cur:
        blocks.append(cur); cur = ''
    if ln.startswith('(') or ln.startswith('[') or cur:
        cur += ln + '\n'
blocks.append(cur)
assert len(blocks) == 4 and blocks[0].startswith('([5]')
polys = ast.literal_eval(blocks[3].strip().replace('(', '[').replace(')', ']'))
assert len(polys) == 4
assert all(len(m) == 3 and len(c) == 2 for F, G in polys for m, c in F + G)
lz = lambda z: all(x == 0 for x in z)
t1 = time.time()


def ez_resid(ci):
    F, G = polys[ci]
    return fadd(fsmul(s2, tEval(F, kR)), fsmul(-1, lmul(S0N, tEval(G, kR))))


# If D' is a square in K, then K[y']/(y'² − D') is not a field, and an element of value 0 need not be written (0, 0) (lzero is a sufficient condition).
# In that case we take √D' = −u/v ∈ K from a nonzero zero divisor u + v·y', convert every element to an element of K (v = 0), and set D' = 1.
z = ez_resid(0)
SQRT_IN_K = not lz(z)
toK = None
if SQRT_IN_K:
    u, v = z[:d], z[d:]
    assert not lz(v) and lz(fadd(kMul(u, u), fsmul(-1, kMul(DP, kMul(v, v))))), 'the norm is not 0 either (not a zero divisor)'
    gx = lambda vec: fmpq_poly([c * lK ** i for i, c in enumerate(vec)])     # γ^i = l^i x^i
    _g, _s, _t = gx(v).xgcd(FX)
    assert _g.degree() == 0
    SN, SD = toGx((-gx(u) * (_s / _g)) % FX)                                  # √D' = SN(γ)/SD
    assert SD > 0 and kMul(SN, SN) == fsmul(SD * SD, DP)
    assert abs(kval(SN) / SD - yP) < mp.mpf(10) ** -2000 * yP, 'wrong sign'
    print("D' is a square in K: √D' = SN/SD, digits of SD", len(str(SD)), ' max digits of SN coefficients', max(len(str(abs(c))) for c in SN))
    toK = lambda a: fadd(fsmul(SD, a[:d]), kMul(a[d:], SN))                   # SD·(u + v·√D')
    gk = [toK(g) for g in (W, U0, U1, U2)]
    g0 = reduce(gcd, [abs(x) for g in gk for x in g])
    W, U0, U1, U2 = [[x // g0 for x in g] + ZERO for g in gk]
    DP_OLD = DP
    DP = list(ONE)
    yP = mp.mpf(1)
    assert lval(W) > 0
    for i, U in enumerate((U0, U1, U2)):
        assert abs(lval(U) / lval(W) - mp.mpf(cons['pstar_500'][i])) < mp.mpf(10) ** (-450)
    print('max digits of generator coefficients after conversion to elements of K', max(len(str(abs(x))) for g in (W, U0, U1, U2) for x in g))
    GENS = [U0, U1, U2, W, R5 + ZERO]
    _src = Path(__file__).read_text(encoding='utf8')
    exec(compile(_src[_src.index('# <<TABLE'):_src.index('# TABLE>>')], 'table', 'exec'), globals())
for ci in range(len(polys)):
    assert lz(ez_resid(ci)), ('not 0', ci)
print(f'eZeroT zero verified for all 4 candidates ({time.time() - t1:.1f} s)')

# ---- Weights: for pair j, ω_{j,k} = 2^NEXP·n_{j,k}, scale mL_j = d_j (made positive, common integer factor removed)
NG = len(loc['W'])
assert [w['S_p1k'] for w in cons['W']] == [w['S'] for w in loc['W']] and NG == 2
WSS, OMGS, MLS, CBS = [], [], [], []
for j in range(NG):
    ws = loc['W'][j]['w']
    assert all(w['d'] == ws[0]['d'] for w in ws)
    els, _den = common([toL(w['n']) for w in ws] + [toL(ws[0]['d'])])
    if toK:
        els = [toK(v) + ZERO for v in els]
    g = reduce(gcd, [abs(x) for v in els for x in v])
    els = [[x // g for x in v] for v in els]
    if lval(els[-1]) < 0: els = [fsmul(-1, v) for v in els]
    Ns, Dd = els[:-1], els[-1]
    wnum = [lval(n) / lval(Dd) for n in Ns]
    for a, b in zip(wnum, cons['W'][j]['w_500']):
        assert abs(a - mp.mpf(b)) < mp.mpf(10) ** -450
    WSS.append(cons['W'][j]['S'])
    OMGS.append([fsmul(2 ** NEXP, n) for n in Ns])
    MLS.append(Dd)
    CBS.append([int(mp.nint(w * 2 ** NEXP)) for w in wnum])
    print(f'pair {j}: S = {WSS[j]}, max digits of ω coefficients', max(len(str(abs(x))) for o in OMGS[j] for x in o), ' digits of mL',
          max(len(str(abs(x))) for x in Dd), ' c̄', CBS[j])
t1 = time.time()
TERMS = {}   # (pair, axis, index m within the pair) -> the term of that candidate (the value of KGradWS.gtermTW). The Lean check is split per candidate (section 23.5)
for j in range(NG):
    assert len(WSS[j]) == 3
    for i in range(3):
        z = list(ZEROL)
        terms = []
        for k, om in reversed(list(zip(WSS[j], OMGS[j]))):
            F, G = polys[k]
            terms.append(lmul(om, fadd(fsmul(s2, tEval(pder(i, F), kR)), fsmul(-1, lmul(S0N, tEval(pder(i, G), kR))))))
            z = fadd(z, terms[-1])
        assert lz(z), ('gradZeroTW is not 0', j, i)
        for m in range(3): TERMS[j, i, m] = terms[2 - m]
        print('  pair', j, 'axis', i, ' control (weights of the last candidate doubled) is 0:', lz(fadd(z, terms[0])))
print(f'gradZeroTW (weights ω) verified for 2 pairs x 3 axes ({time.time() - t1:.1f} s)')

# ---- Bracketing and signs (same formulas as ksgn and qsgn in Lean)
B = int(sys.argv[sys.argv.index('--bits') + 1]) if '--bits' in sys.argv else 4000
KB = B - 400
DG = 2 ** B
gl = int(mp.floor(gam * DG)) - 1
gh = gl + 2


def fsign(num, den):
    v = sum(Fr(c) * Fr(num, den) ** i for i, c in enumerate(Pf))
    return (v > 0) - (v < 0)


assert fsign(gl, DG) * fsign(gh, DG) < 0
sqb = []
for i in range(d):
    lo = (2 ** KB * gl ** i) // (DG ** i)
    hi = -((-(2 ** KB) * gh ** i) // (DG ** i))
    sqb.append((lo, hi))


def loHi(c):
    a = b = 0
    for cm, (l, h) in zip(c, sqb):
        if cm > 0: a += cm * l; b += cm * h
        elif cm < 0: a += cm * h; b += cm * l
    return a, b


def ksgn(c):
    if all(x == 0 for x in c): return 0
    l, h = loHi(c)
    if l > 0: return 1
    if h < 0: return -1
    return None


def comb(a, b, c):
    if b == 0: return a
    if a == 0: return b
    if a == b: return a
    return a * c


def qsgn(u, v):
    a, b = ksgn(u), ksgn(v)
    if a is None or b is None: return None
    if b == 0 or a == 0 or a == b: return comb(a, b, 0)
    c = ksgn(fadd(kMul(u, u), fsmul(-1, kMul(DP, kMul(v, v)))))
    return None if c is None else comb(a, b, c)


def lsgn(x): return qsgn(x[:d], x[d:])



DN, qlo, qhi = int(cons['D']), [int(x) for x in cons['qlo']], [int(x) for x in cons['qhi']]
# Integers of the boxes and weights of the near region (same values as IcoIcoNearS.lean, light item 6 of A14s2)
srcN = (OUT / 'IcoIcoNearS.lean').read_text(encoding='utf8')
mX = re.search(r'def XS : SC := \{ D := (\d+), qlo := (\[[^\]]*\]), qhi := (\[[^\]]*\])', srcN)
assert (int(mX.group(1)), ast.literal_eval(mX.group(2)), ast.literal_eval(mX.group(3))) == (DN, qlo, qhi)
WLTXT = '[' + ', '.join('[' + ', '.join(f'({k}, {cb})' for k, cb in zip(S, C)) + ']' for S, C in zip(WSS, CBS)) + ']'
assert f'def WlS : List (List (Nat × Nat)) := {WLTXT}' in srcN and f'def etaS : Int := {ETA}' in srcN
sg = {'D\'': ksgn(DP), 'r5': ksgn(R5), 'W': lsgn(W)}
for i, U in enumerate([U0, U1, U2]):
    sg[f'q{i}lo'] = lsgn(fadd(fsmul(DN, U), fsmul(-qlo[i], W)))
    sg[f'q{i}hi'] = lsgn(fadd(fsmul(qhi[i], W), fsmul(-DN, U)))
sg['slo'] = lsgn(fadd(fsmul(DN, S0N), fsmul(-(s2 * qlo[3]), ONEL)))
sg['shi'] = lsgn(fadd(fsmul(s2 * qhi[3], ONEL), fsmul(-DN, S0N)))
for j in range(NG):
    sg[f'm{j}pos'] = lsgn(MLS[j])
    for k, om, cb in zip(WSS[j], OMGS[j], CBS[j]):
        sg[f'w{j}.{k}pos'] = lsgn(om)
        sg[f'w{j}.{k}lo'] = lsgn(fadd(om, fsmul(-(cb - ETA), MLS[j])))
        sg[f'w{j}.{k}hi'] = lsgn(fadd(fsmul(cb + ETA, MLS[j]), fsmul(-1, om)))
print(f'signs (B = {B}, KB = {KB})', sg)
print(f'total {time.time() - T0:.0f} s')
assert all(s == 1 for s in sg.values()), 'some signs are not decided (increase --bits)'
if DRY:
    sys.exit(0)
# ---- Output
L = lambda a: '[' + ', '.join(str(x) for x in a) + ']'
hdr = '-- Generated by lean/tools/a12/gen_kz_icoico.py (A14 stage 3). Do not edit.\n'


def wr(path, text):
    """Do not write if the content is the same (keep the timestamps of files already checked)."""
    if path.exists() and path.read_text(encoding='utf8') == text:
        return False
    path.write_text(text, encoding='utf8')
    print('  wrote', path.name)
    return True


OMLS = []
for j in range(NG):
    o = [ZEROL] * 4
    for k, om in zip(WSS[j], OMGS[j]): o[k] = om
    OMLS.append(o)
DNOTE = ('`Dp = 1`: the element `D` of `f6_icoinico_field3.json` is a square in `K` (the generator finds `√D ∈ K` from a\n'
         'zero divisor of `K[y]/(y² − D)` and checks its square and its sign), so every element here is an element of `K`\n'
         '(`u ++ 0`) and `L = K[√1]` is used only to keep the shape of dodindod.') if SQRT_IN_K else \
        '`Dp` is the element `D` of `K` of `f6_icoinico_field3.json` times a square, with integer coefficients.'
data = hdr + f"""import PackLean.A12.KTab
import PackLean.A12.LExt

/-! # A14 stage 3: the data of `K` and `L = K[√D']` for icoinico (`f` of degree {d}, the table of `U^m W^(4−|m|)` and its `r` multiples)

`Pf` is the monic polynomial of `γ = lK · s₀` (`f0 = f6_icoinico_poly` rescaled: `Pf[i] · lead0 = f0[i] · lK^({d} − i)`).
{DNOTE}
`gens = [U₀, U₁, U₂, W, r]` in `L`: `W + U₀ i + U₁ j + U₂ k = q · conj q̂` (`q` the homogeneous quaternion of
`field3`), `r = r5 ++ 0` with `r5 ∈ K`, `r5 = kR √5`.  `s0n = (({CA} kR + r5) x) ++ 0` (value
`kR ({CA} + √5) γ = {CD} kR lK · S₀`, `S₀ = (({CA} + √5)/{CD}) s₀`).
`omL[j][k]` is the weight `ω_{{j,k}}` of candidate `k` in the W group `j` and `mL[j]` the scale of the group
(`w*_{{j,k}} = val ω_{{j,k}} / (2^{NEXP} val mL_j)`; the multipliers of P1k are `n_{{j,k}} / d_j`, no inverse is taken).
`sqb` brackets `2^{KB} γ^i` from `γ ∈ [gl / 2^{B}, gh / 2^{B}]`. -/

namespace PackLean.A12.Test.IcoIcoKD
open PackLean.A12 PackLean.A12.KTab

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Pf : UP := {L(Pf)}
def f0 : UP := {L(P0)}
def lead0 : Int := {lead}
def lK : Int := {lK}
def kR : Int := {kR}
def gl : Int := {gl}
def gh : Int := {gh}
def DG : Int := 2 ^ {B}
def oneK : List Int := {L(ONE)}
def xg : List Int := {L(XG)}
def Dp : List Int := {L(DP)}
def r5 : List Int := {L(R5)}
def oneL : List Int := {L(ONEL)}
def gens : List (List Int) := [
  {(',' + chr(10) + '  ').join(L(g) for g in GENS)}]
def s0n : List Int := {L(S0N)}
def omL : List (List (List Int)) := [
  {(',' + chr(10) + '  ').join('[' + (',' + chr(10) + '   ').join(L(g) for g in o) + ']' for o in OMLS)}]
def mL : List (List Int) := [
  {(',' + chr(10) + '  ').join(L(g) for g in MLS)}]
def sqb : List (Int × Int) := [{', '.join(f'({a}, {b})' for a, b in sqb)}]

def tab : List TRow := [
  {(',' + chr(10) + '  ').join(f'⟨{L(v)}, {j}, {g}, {L(e)}⟩' for v, j, g, e in rows)}]

end PackLean.A12.Test.IcoIcoKD
"""
wr(OUT / 'IcoIcoKD.lean', data)
print('IcoIcoKD.lean', len(data) // 1000, 'KB')
TD = OUT / 'IcoIcoKT'
TD.mkdir(exist_ok=True)
chunks = []
lo = 1
while lo < len(rows):
    n = min(CH, len(rows) - lo)
    nm = f'R{len(chunks):02d}'
    chunks.append((nm, lo, n))
    wr(TD / f'{nm}.lean', hdr + f"""import PackLean.A12.Test.IcoIcoKD

/-! A14 stage 3: rows {lo}–{lo + n - 1} of the icoinico table (each one `lmul`). -/

namespace PackLean.A12.Test.IcoIcoKT.{nm}
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.IcoIcoKD

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ok : rowsOk (lmul Pf Dp) gens tab {lo} {n} = true := by decide +kernel

end PackLean.A12.Test.IcoIcoKT.{nm}
""")
    lo += n
for old in TD.glob('R*.lean'):
    if old.stem not in {c[0] for c in chunks}: old.unlink()
print('table chunks', len(chunks), 'files')
json.dump({'chunks': chunks, 'nrows': len(rows), 'lK': lK, 'B': B, 'KB': KB, 'WS': WSS, 'CB': CBS,
           'sqrt_in_K': SQRT_IN_K}, open(TD / 'meta.json', 'w', encoding='utf8'))

OPEN = """open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.KSideB PackLean.A12.Test.IcoIcoKD
open PackLean.A12.NearX
open PackLean.D28 (fadd fsmul nth)
open PackLean.A12.NearS (wFs)
open PackLean.A12.Test.IcoIcoNearS (XS candsS WlS etaS)
open PackLean.P1k.IcoIcoEq.PEq (Pe)
"""
IMPZ = """import PackLean.A12.Test.IcoIcoKD
import PackLean.A12.Test.IcoIcoNearS
import PackLean.A12.NearQxSound
import PackLean.A12.NearS3K
import PackLean.A12.KSideB
"""
ZL = '(List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0)'
S2 = f'({CD} * kR * lK)'
wr(OUT / 'IcoIcoKZ.lean', hdr + IMPZ + f"""
/-! A14 stage 3: the checks of `K` and `L` for icoinico other than the table and the zero tests, in the form of
`A12/KSide.lean` (`FrameB`, `kside_gen`): `Pf` monic with a root in `[gl, gh] / 2^{B}`, the bracket `sqb`, the
shapes, `Dp > 0`, `r5² = 5 kR²` with `r5 > 0`, the head row, the signs of `W`, of the box of `(p*, S₀)` and of the
weights (`wsgB`: `mL_j > 0`, `ω_{{j,k}} > 0`, `ω_{{j,k}}` against `(c̄_{{j,k}} ∓ eta) mL_j`; all in `L` by `lsgF`), and
`bridge`: `Pf[i] · lead0 = f0[i] · lK^({d} − i)` (`f0` the polynomial of the paper, `Pf` its monic form). -/

namespace PackLean.A12.Test.IcoIcoKZ
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem monic : monicOk Pf = true := by decide +kernel
theorem root : rootOk Pf gl gh DG = true := by decide +kernel
theorem sqb_len : sqb.length = Pf.length - 1 := by decide +kernel
theorem brk : brkOkK sqb gl gh DG {KB} = true := by decide +kernel
theorem one_eq : oneK = 1 :: List.replicate (Pf.length - 2) 0 := by decide +kernel
theorem xg_eq : xg = 0 :: 1 :: List.replicate (Pf.length - 3) 0 := by decide +kernel
theorem lens : oneK.length = Pf.length - 1 ∧ xg.length = Pf.length - 1 ∧ Dp.length = Pf.length - 1 ∧
    r5.length = Pf.length - 1 := by decide +kernel
theorem dp_pos : ksgn sqb Dp = some 1 := by decide +kernel
theorem r5_sq : kMul Pf r5 r5 = fsmul (5 * kR * kR) oneK := by decide +kernel
theorem r5_pos : ksgn sqb r5 = some 1 := by decide +kernel
theorem kR_pos : 0 < kR := by decide +kernel
theorem lK_pos : 0 < lK := by decide +kernel
theorem gens5 : gens.length = 5 := by decide +kernel
theorem gens_len : lensB (2 * (Pf.length - 1)) gens = true := by decide +kernel
theorem oneL_eq : oneL = oneK ++ List.replicate (Pf.length - 1) 0 := by decide +kernel
theorem r_eq : nth gens 4 [] = r5 ++ List.replicate (Pf.length - 1) 0 := by decide +kernel
theorem s0n_eq : s0n = kMul Pf (fadd (fsmul ({CA} * kR) oneK) (fsmul {CB_} r5)) xg ++
    List.replicate (Pf.length - 1) 0 := by
  decide +kernel
theorem head : headOk oneL gens tab = true := by decide +kernel
theorem ntab : tab.length = {len(rows)} := by decide +kernel
theorem W_pos : lsgF Pf sqb Dp (nth gens 3 []) = some 1 := by decide +kernel
theorem qbox : ∀ i < 3,
    lsgF Pf sqb Dp (fadd (fsmul XS.D (nth gens i [])) (fsmul (-(nth XS.qlo i 0)) (nth gens 3 []))) = some 1 ∧
    lsgF Pf sqb Dp (fadd (fsmul (nth XS.qhi i 0) (nth gens 3 [])) (fsmul (-XS.D) (nth gens i []))) = some 1 := by
  decide +kernel
theorem sbox :
    lsgF Pf sqb Dp (fadd (fsmul XS.D s0n) (fsmul (-({S2[1:-1]} * nth XS.qlo 3 0)) oneL)) = some 1 ∧
    lsgF Pf sqb Dp (fadd (fsmul ({S2[1:-1]} * nth XS.qhi 3 0) oneL) (fsmul (-XS.D) s0n)) = some 1 := by
  decide +kernel
theorem wlen : wlenB (2 * (Pf.length - 1)) candsS.length WlS omL mL = true := by decide +kernel
theorem wsg : wsgB (lsgF Pf sqb Dp) WlS etaS omL mL = true := by decide +kernel
theorem ps_eq : Pe.ps = [5] := by decide +kernel
theorem ncand : candsS.length = 4 := by decide +kernel
theorem nwl : WlS.length = {NG} := by decide +kernel
theorem bridge : ((List.range Pf.length).all fun i =>
    decide (nth Pf i 0 * lead0 = nth f0 i 0 * lK ^ (Pf.length - 1 - i))) = true ∧ f0.length = Pf.length := by
  decide +kernel

end PackLean.A12.Test.IcoIcoKZ
""")
for i in range(4):
    wr(OUT / f'IcoIcoKE{i}.lean', hdr + IMPZ + f"""
/-! A14 stage 3: `Φ_k(p*) = 0` in `L` for icoinico candidate {i} (`nth candsS {i}`), by the table. -/

namespace PackLean.A12.Test.IcoIcoKE{i}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem wf : wfB (F0P Pe (nth candsS {i} cd0)) = true ∧ wfB (GP Pe (nth candsS {i} cd0)) = true := by
  decide +kernel

theorem ez : eZeroT (lmul Pf Dp) (lzero Pf)
    {ZL} tab kR 4 {S2} s0n
    (F0P Pe (nth candsS {i} cd0)) (GP Pe (nth candsS {i} cd0)) = true := by
  decide +kernel

end PackLean.A12.Test.IcoIcoKE{i}
""")
for j in range(NG):
    for i in range(3):
        GT = (f'(lmul Pf Dp)\n    {ZL} tab kR 4 {S2} s0n {i}\n'
              f'    Pe candsS (fun k => nth (nth omL {j} []) k []) (nth WlS {j} [])')
        for m in range(3):
            wr(OUT / f'IcoIcoKGP{j}{i}{m}.lean', hdr + IMPZ + f"""import PackLean.A12.KGradWS

/-! A14 stage 3: the term of entry {m} (candidate {WSS[j][m]}) of the W group {j} of icoinico in gradZero on axis {i}:
`ω · (s₂ · tEval (∂_{i} F) − S₀' · tEval (∂_{i} G)) = E` (`KGradWS.gtermW`; `E` is data, computed by the generator).
`gradZeroTW` of the whole group in one kernel computation went past the memory limit of a runner. -/

namespace PackLean.A12.Test.IcoIcoKGP{j}{i}{m}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def E : List Int := {L(TERMS[j, i, m])}

theorem t : gtermW {GT} {m} E = true := by
  decide +kernel

end PackLean.A12.Test.IcoIcoKGP{j}{i}{m}
""")
        PN = [f'IcoIcoKGP{j}{i}{m}' for m in range(3)]
        wr(OUT / f'IcoIcoKG{j}{i}.lean', hdr + ''.join(f'import PackLean.A12.Test.{n}\n' for n in PN) + f"""
/-! A14 stage 3: gradZero on axis {i} for the W group {j} of icoinico with the weights `ω_{{{j},k}} = omL[{j}][k]`
(elements of `L`), by the table (`gradZeroTW` on the list `wFs`, the form of `KSide.kside_gen`), from the three
terms `IcoIcoKGP{j}{i}0`–`2` and the zero test of their sum (`KGradWS.gradZeroTW_of_terms3`). -/

namespace PackLean.A12.Test.IcoIcoKG{j}{i}
{OPEN}open PackLean.A12.Test

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem wl : (nth WlS {j} []).length = 3 := by decide +kernel

theorem z : lzero Pf (esum {ZL}
    [{', '.join(n + '.E' for n in PN)}]) = true := by
  decide +kernel

theorem gz : gradZeroTW (lmul Pf Dp) (lzero Pf)
    {ZL} tab kR 4 {S2} s0n {i}
    (wFs Pe candsS (fun k => nth (nth omL {j} []) k []) (nth WlS {j} [])) = true :=
  gradZeroTW_of_terms3 wl {' '.join(n + '.t' for n in PN)} z

end PackLean.A12.Test.IcoIcoKG{j}{i}
""")
print('wrote IcoIcoKD, KZ, KE0 to KE3, KG00 to KG' + f'{NG - 1}2 and the table chunks')


def chain(i):
    nm, lo, n = chunks[i]
    if i == len(chunks) - 1:
        return f'IcoIcoKT.{nm}.ok'
    rest = sum(c[2] for c in chunks[i + 1:])
    return f'(rowsOk_add _ _ _ {lo} {n} {rest} IcoIcoKT.{nm}.ok {chain(i + 1)})'


wr(OUT / 'IcoIcoKRows.lean', hdr + '\n'.join(f'import PackLean.A12.Test.IcoIcoKT.{c[0]}' for c in chunks) + f"""
import PackLean.A12.Test.IcoIcoKZ

/-! A14 stage 3: the table of icoinico, all rows (the segments `IcoIcoKT.R*` joined). -/

namespace PackLean.A12.Test.IcoIcoKRows
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.IcoIcoKD

set_option maxRecDepth 100000

theorem rows : rowsOk (lmul Pf Dp) gens tab 1 (tab.length - 1) = true := by
  rw [IcoIcoKZ.ntab]
  exact {chain(0)}

end PackLean.A12.Test.IcoIcoKRows
""")
ezc = '\n'.join(f'  · exact ⟨IcoIcoKE{i}.wf.1, IcoIcoKE{i}.wf.2, IcoIcoKE{i}.ez⟩' for i in range(4))
gzc = '\n'.join(f'  · exact IcoIcoKG{j}{i}.gz' for j in range(NG) for i in range(3))
wr(OUT / 'IcoIcoKAll.lean', hdr + 'import PackLean.A12.Test.IcoIcoKRows\n' +
    '\n'.join(f'import PackLean.A12.Test.IcoIcoKE{i}' for i in range(4)) + '\n' +
    '\n'.join(f'import PackLean.A12.Test.IcoIcoKG{j}{i}' for j in range(NG) for i in range(3)) + f"""
import PackLean.A12.KSide

/-! A14 stage 3: the checks of icoinico joined in the forms that `KSide.kside_gen` takes: the frame (`FrameB`),
`ez_all` (every candidate) and `gz_all` (every W group, every axis).  Generated, so that the hand-written `kside`
does not name the candidates or the W groups (`plan/A14s2_review.md`, item 2). -/

namespace PackLean.A12.Test.IcoIcoKAll
{OPEN}open PackLean.A12.KSide (FrameB)
open PackLean.A12.Test

set_option maxRecDepth 100000

theorem frame : FrameB Pf gl gh DG {KB} sqb oneK xg Dp r5 kR :=
  ⟨IcoIcoKZ.monic, IcoIcoKZ.root, IcoIcoKZ.sqb_len, IcoIcoKZ.brk, IcoIcoKZ.one_eq, IcoIcoKZ.xg_eq,
    IcoIcoKZ.lens.1, IcoIcoKZ.lens.2.1, IcoIcoKZ.lens.2.2.1, IcoIcoKZ.lens.2.2.2, IcoIcoKZ.dp_pos, IcoIcoKZ.r5_sq,
    IcoIcoKZ.r5_pos, IcoIcoKZ.kR_pos⟩

theorem ez_all : ∀ k < candsS.length,
    wfB (F0P Pe (nth candsS k cd0)) = true ∧ wfB (GP Pe (nth candsS k cd0)) = true ∧
    eZeroT (lmul Pf Dp) (lzero Pf) {ZL}
      tab kR 4 {S2} s0n (F0P Pe (nth candsS k cd0)) (GP Pe (nth candsS k cd0)) = true := by
  intro k hk
  rw [IcoIcoKZ.ncand] at hk
  interval_cases k
{ezc}

theorem gz_all : ∀ j < WlS.length, ∀ i < 3,
    gradZeroTW (lmul Pf Dp) (lzero Pf) {ZL}
      tab kR 4 {S2} s0n i (wFs Pe candsS (fun k => nth (nth omL j []) k []) (nth WlS j [])) = true := by
  intro j hj i hi
  rw [IcoIcoKZ.nwl] at hj
  interval_cases j <;> interval_cases i
{gzc}

end PackLean.A12.Test.IcoIcoKAll
""")
KDM = 'PackLean.A12.Test.IcoIcoKD'
KSB = 'PackLean.A12.KSideB'
KWS = 'PackLean.A12.KGradWS'
TP = 'PackLean.A12.Test.'
items = ['PackLean.A12.LExt:' + KDM, 'PackLean.A12.LExt:' + KSB, KWS] + \
    [KDM + ':' + f'PackLean.A12.Test.IcoIcoKT.{c[0]}' for c in chunks] + \
    [KDM + ',' + KSB + ':' + m for m in ['PackLean.A12.Test.IcoIcoKZ'] +
     [f'PackLean.A12.Test.IcoIcoKE{i}' for i in range(4)]] + \
    [KDM + ',' + KSB + ',' + KWS + ':' + f'{TP}IcoIcoKGP{j}{i}{m}'
     for j in range(NG) for i in range(3) for m in range(3)] + \
    [','.join(f'{TP}IcoIcoKGP{j}{i}{m}' for m in range(3)) + ':' + f'{TP}IcoIcoKG{j}{i}'
     for j in range(NG) for i in range(3)]
(ROOT / 'lean' / 'tools' / 'a12' / 'kz_icoico_items.txt').write_text('\n'.join(items) + '\n', encoding='utf8')
print('targets', len(items), '(lean/tools/a12/kz_icoico_items.txt)')
