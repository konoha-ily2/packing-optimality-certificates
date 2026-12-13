"""A14 stage 2: write the K side of dodindod (the 4 candidates with Φ_k(p*) = 0, 3 axes of gradZero with real weights, and the signs of the boxes for p* and S₀ and of the weights) in the form of
A12.KTab and KGradW. A copy of gen_kz_octoct.py.

K = ℤ[y]/(g), where g is f6_dodindod_poly (degree 28) made monic with γ = l·s₀. L = K[√D'] (`LS` in A12/LExt.lean).
D' is D from field.json (an element of K, with a rational denominator) multiplied by a square to get integer coefficients (y' = √D' = y·s·t).
The rotation quaternion (1, a, b, c) is an element of L (u + v·y). The generators U₀, U₁, U₂, W are in L, and r = r₅ ++ 0 (r₅ ∈ K, value k·√5).
S₀ = C0·s₀ = (2 + √5)γ/(2l), so s0n = ((2k + r₅)·x) ++ 0 and the value is 2kl·S₀ (s₂ = 2kl).
Weights: ω_k = 2^NEXP·Ω_k (w*_k = val(Ω_k)/Mw, where Mw is a positive integer), wR = val(ω_k)/Mw.

The coefficients of F0P and GP are the output of a Lean #eval (lean/tools/a12/doddod_fg_dump.txt, Scratch/DodDodFGDump.lean).
Here we replay Lean's kMul, lmul, tEval, eZeroT, gradZeroTW, ksgn and qsgn in Python, check the zeros and signs, and then write the files.

Usage: python -X utf8 lean/tools/a12/gen_kz_doddod.py [--dry]
"""
import ast, json, sys, time
from fractions import Fraction as Fr
from math import gcd
from functools import reduce
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parents[3]
GO = ROOT / 'pp' / 'global_opt'
OUT = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test'
CH = 5
DRY = '--dry' in sys.argv
NEXP = 24
T0 = time.time()


def js(e):
    return ast.literal_eval(e) if isinstance(e, str) else e


fld = json.load(open(GO / 'f6' / 'f6_dodindod_field.json', encoding='utf8'))
pj = json.load(open(GO / 'f6' / 'f6_dodindod_poly.json', encoding='utf8'))
loc = json.load(open(GO / 'f6' / 'f6_dodindod_local.json', encoding='utf8'))
P0 = [int(c) for c in js(pj['coeffs_low_to_high'])]
d = len(P0) - 1
assert d == 28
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
QH = [int(c) for c in js(json.load(open(GO / 'd44_rhat.json', encoding='utf8'))['dodindod']['q_num'])]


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


def toG(e):
    """An element Σ n_i x^i / den of K (x = γ/l) -> (integer vector in the basis of γ, denominator)."""
    e = js(e)
    n = upPad(d, [int(c) for c in e['num_low_to_high']])
    assert len(n) == d
    dn = int(e['den']) * lK ** (d - 1)
    v = [c * lK ** (d - 1 - i) for i, c in enumerate(n)]
    g = reduce(gcd, [abs(x) for x in v] + [dn])
    return [x // g for x in v], dn // g


# ---- D': D·(s t)² = Dvec·t (Ddn = s²·t)
Dvec, Ddn = toG(fld['D'])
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
    """An element u + v·y of L -> (integer vector U ++ V (value U + V·y'), denominator)."""
    e = js(e)
    (un, ud), (vn, vd) = toG(e['u']), toG(e['v'])
    vd *= YS
    den = ud * vd // gcd(ud, vd)
    vec = fsmul(den // ud, un) + fsmul(den // vd, vn)
    g = reduce(gcd, [abs(x) for x in vec] + [den])
    return [x // g for x in vec], den // g


def common(els):
    den = reduce(lambda a, b: a * b // gcd(a, b), [dn for _, dn in els])
    return [fsmul(den // dn, v) for v, dn in els], den


Qs, qden = common([(ONE + ZERO, 1)] + [toL(fld['elems'][n]) for n in 'abc'])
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
r5e = js(fld['elems']['r5'])
assert all(int(c) == 0 for c in js(r5e['v'])['num_low_to_high'])
R5, kR = toG(r5e['u'])       # value R5(γ)/kR = √5 -> R5(γ) = kR·√5
assert kMul(R5, R5) == fsmul(5 * kR * kR, ONE)
print('digits of k (multiplier of r₅)', len(str(kR)), ' max digits of r₅ coefficients', max(len(str(abs(c))) for c in R5))

# ---- Numerical values
mp.mp.dps = 9000
fpoly = lambda t: sum(mp.mpf(c) * t ** i for i, c in enumerate(Pf))
gam = mp.findroot(fpoly, mp.mpf(pj['s_60']) * lK)
kval = lambda c: sum(mp.mpf(x) * gam ** i for i, x in enumerate(c))
yP = mp.sqrt(kval(DP))
lval = lambda c: kval(c[:d]) + yP * kval(c[d:])
assert kval(DP) > 0
assert abs(kval(R5) - kR * mp.sqrt(5)) < mp.mpf(10) ** -2000 * kR
if lval(W) < 0:
    W, U0, U1, U2 = [fsmul(-1, v) for v in (W, U0, U1, U2)]
cons = json.load(open(ROOT / 'lean' / 'tools' / 'a12' / 'doddod_near_consts.json', encoding='utf8'))
pst = [lval(U) / lval(W) for U in (U0, U1, U2)]
for i in range(3):
    assert abs(pst[i] - mp.mpf(cons['pstar_500'][i])) < mp.mpf(10) ** (-450), (i, mp.nstr(pst[i], 20))
print('p* agrees with the value in doddod_near_consts.json to 450 digits, W ≈', mp.nstr(lval(W), 8))

GENS = [U0, U1, U2, W, R5 + ZERO]
ONEL = ONE + ZERO
ZEROL = ZERO + ZERO
S0N = kMul(fadd(fsmul(2 * kR, ONE), R5), XG) + ZERO
s2 = 2 * kR * lK
assert abs(lval(S0N) / s2 - mp.mpf(cons['S0_500'])) < mp.mpf(10) ** -450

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


txt = (ROOT / 'lean' / 'tools' / 'a12' / 'doddod_fg_dump.txt').read_text(encoding='utf8')
assert txt.startswith('ps [5]')
txt = txt[txt.index('\n') + 1:].strip().replace('(', '[').replace(')', ']')
polys = ast.literal_eval(txt)
assert len(polys) == 4
assert all(len(m) == 3 and len(c) == 2 for F, G in polys for m, c in F + G)
lz = lambda z: all(x == 0 for x in z)
t1 = time.time()
for ci, (F, G) in enumerate(polys):
    z = fadd(fsmul(s2, tEval(F, kR)), fsmul(-1, lmul(S0N, tEval(G, kR))))
    assert lz(z), ('not 0', ci)
print(f'eZeroT zero verified for all 4 candidates ({time.time() - t1:.1f} s)')

# ---- Weights ω_k (pair 0, S = 0, 1, 3)
assert loc['W'][0]['S'] == [0, 1, 3]
WS = loc['W'][0]['S']
Om, Mw = common([toL(w) for w in js(loc['W'][0]['w'])])
wnum = [lval(o) / Mw for o in Om]
for a, b in zip(wnum, cons['W'][0]['w_500']):
    assert abs(a - mp.mpf(b)) < mp.mpf(10) ** -450
OMG = [fsmul(2 ** NEXP, o) for o in Om]
CB = [int(mp.nint(w * 2 ** NEXP)) for w in wnum]
print('max digits of ω coefficients', max(len(str(abs(x))) for o in OMG for x in o), ' digits of Mw', len(str(Mw)), ' c̄', CB)
t1 = time.time()
for i in range(3):
    z = list(ZEROL)
    for k, om in reversed(list(zip(WS, OMG))):
        F, G = polys[k]
        z = fadd(z, lmul(om, fadd(fsmul(s2, tEval(pder(i, F), kR)), fsmul(-1, lmul(S0N, tEval(pder(i, G), kR))))))
    assert lz(z), ('gradZeroTW is not 0', i)
    F, G = polys[WS[0]]
    z2 = fadd(z, lmul(OMG[0], fadd(fsmul(s2, tEval(pder(i, F), kR)), fsmul(-1, lmul(S0N, tEval(pder(i, G), kR))))))
    print('  axis', i, ' control (weights of candidate 0 doubled) is 0:', lz(z2))
print(f'gradZeroTW (weights ω) verified on all 3 axes ({time.time() - t1:.1f} s)')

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
sg = {'D\'': ksgn(DP), 'r5': ksgn(R5), 'W': lsgn(W)}
for i, U in enumerate([U0, U1, U2]):
    sg[f'q{i}lo'] = lsgn(fadd(fsmul(DN, U), fsmul(-qlo[i], W)))
    sg[f'q{i}hi'] = lsgn(fadd(fsmul(qhi[i], W), fsmul(-DN, U)))
sg['slo'] = lsgn(fadd(fsmul(DN, S0N), fsmul(-(s2 * qlo[3]), ONEL)))
sg['shi'] = lsgn(fadd(fsmul(s2 * qhi[3], ONEL), fsmul(-DN, S0N)))
for k, om, cb in zip(WS, OMG, CB):
    sg[f'w{k}pos'] = lsgn(om)
    sg[f'w{k}lo'] = lsgn(fadd(om, fsmul(-(cb - 1) * Mw, ONEL)))
    sg[f'w{k}hi'] = lsgn(fadd(fsmul((cb + 1) * Mw, ONEL), fsmul(-1, om)))
print(f'signs (B = {B}, KB = {KB})', sg)
print(f'total {time.time() - T0:.0f} s')
assert all(s == 1 for s in sg.values()), 'some signs are not decided (increase --bits)'
if DRY:
    sys.exit(0)
# ---- Output
L = lambda a: '[' + ', '.join(str(x) for x in a) + ']'
hdr = '-- Generated by lean/tools/a12/gen_kz_doddod.py (A14 stage 2). Do not edit.\n'
OML = [ZEROL] * 4
for k, om in zip(WS, OMG): OML[k] = om
data = hdr + f"""import PackLean.A12.KTab
import PackLean.A12.LExt

/-! # A14 stage 2: the data of `K` and `L = K[√D']` for dodindod (`f` of degree 28, the table of `U^m W^(4−|m|)` and its `r` multiples)

`Pf` is the monic polynomial of `γ = lK · s₀` (`f6_dodindod_poly` rescaled).  `Dp` is the element `D` of `K` of
`f6_dodindod_field.json` times a square, with integer coefficients.  `gens = [U₀, U₁, U₂, W, r]` in `L`:
`W + U₀ i + U₁ j + U₂ k = q · conj q̂` (`q = (1, a, b, c)` with its denominator cleared), `r = r5 ++ 0` with
`r5 ∈ K`, `r5 = kR √5`.  `s0n = ((2 kR + r5) x) ++ 0` (value `kR (2 + √5) γ = 2 kR lK · S₀`, `S₀ = (1 + √5/2) s₀`).
`omL[k]` is the weight `ω_k` of candidate `k` (`w*_k = val ω_k / (2^{NEXP} Mw)`; candidate 2 is not in the W group).
`sqb` brackets `2^{KB} γ^i` from `γ ∈ [gl / 2^{B}, gh / 2^{B}]`. -/

namespace PackLean.A12.Test.DodDodKD
open PackLean.A12 PackLean.A12.KTab

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Pf : UP := {L(Pf)}
def lK : Int := {lK}
def kR : Int := {kR}
def Mw : Int := {Mw}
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
def omL : List (List Int) := [
  {(',' + chr(10) + '  ').join(L(g) for g in OML)}]
def sqb : List (Int × Int) := [{', '.join(f'({a}, {b})' for a, b in sqb)}]

/-- The sign of an element of `L` (`u ++ v`, value `u + √D' v`). -/
def lsg (x : List Int) : Option Int :=
  qsgn (kMul Pf) (ksgn sqb) Dp (x.take (Pf.length - 1)) (x.drop (Pf.length - 1))

def tab : List TRow := [
  {(',' + chr(10) + '  ').join(f'⟨{L(v)}, {j}, {g}, {L(e)}⟩' for v, j, g, e in rows)}]

end PackLean.A12.Test.DodDodKD
"""
(OUT / 'DodDodKD.lean').write_text(data, encoding='utf8')
TD = OUT / 'DodDodKT'
TD.mkdir(exist_ok=True)
for old in TD.glob('R*.lean'): old.unlink()
chunks = []
lo = 1
while lo < len(rows):
    n = min(CH, len(rows) - lo)
    nm = f'R{len(chunks):02d}'
    chunks.append((nm, lo, n))
    (TD / f'{nm}.lean').write_text(hdr + f"""import PackLean.A12.Test.DodDodKD

/-! A14 stage 2: rows {lo}–{lo + n - 1} of the dodindod table (each one `lmul`). -/

namespace PackLean.A12.Test.DodDodKT.{nm}
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.DodDodKD

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ok : rowsOk (lmul Pf Dp) gens tab {lo} {n} = true := by decide +kernel

end PackLean.A12.Test.DodDodKT.{nm}
""", encoding='utf8')
    lo += n
print('table chunks', len(chunks), 'files')
json.dump({'chunks': chunks, 'nrows': len(rows), 'lK': lK, 'B': B, 'KB': KB, 'WS': WS, 'CB': CB},
          open(TD / 'meta.json', 'w', encoding='utf8'))

OPEN = """open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.Test.DodDodKD PackLean.A12.NearX
open PackLean.D28 (fadd fsmul nth)
open PackLean.A12.NearS (wFs)
open PackLean.A12.Test.DodDodNearS (XS candsS WlS)
open PackLean.P1k.DodDodEq.PEq (Pe)
"""
IMPZ = """import PackLean.A12.Test.DodDodKD
import PackLean.A12.Test.DodDodNearS
import PackLean.A12.NearQxSound
import PackLean.A12.NearS3K
"""
ZL = '(List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0)'
S2 = '(2 * kR * lK)'
wchk = ' ∧\n    '.join(
    f'lsg (nth omL {k} []) = some 1 ∧\n    lsg (fadd (nth omL {k} []) (fsmul (-(({cb} - etaS) * Mw)) oneL)) = some 1 ∧\n'
    f'    lsg (fadd (fsmul (({cb} + etaS) * Mw) oneL) (fsmul (-1) (nth omL {k} []))) = some 1' for k, cb in zip(WS, CB))
(OUT / 'DodDodKZ.lean').write_text(hdr + IMPZ + f"""
/-! A14 stage 2: the checks of `K` and `L` for dodindod other than the table and the zero tests: `Pf` monic with a
root in `[gl, gh] / 2^{B}`, the bracket `sqb`, the shapes, `Dp > 0`, `r5² = 5 kR²` with `r5 > 0`, the head row, the
signs of `W`, of the box of `(p*, S₀)` and of the weights `ω_k` against `(c̄_k ∓ eta) Mw` (all in `L` by `lsg`). -/

namespace PackLean.A12.Test.DodDodKZ
{OPEN}open PackLean.A12.Test.DodDodNearS (etaS)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem monic : monicOk Pf = true := by decide +kernel
theorem root : rootOk Pf gl gh DG = true := by decide +kernel
theorem sqb_len : sqb.length = Pf.length - 1 := by decide +kernel
theorem brk : brkOkK sqb gl gh DG {KB} = true := by decide +kernel
theorem pf_len : Pf.length - 1 = {d} := by decide +kernel
theorem shape : gens.length = 5 ∧ (gens.all (fun g => g.length == 2 * (Pf.length - 1))) = true ∧
    oneK.length = Pf.length - 1 ∧ xg.length = Pf.length - 1 ∧ Dp.length = Pf.length - 1 ∧
    r5.length = Pf.length - 1 ∧ omL.length = 4 ∧ (omL.all (fun g => g.length == 2 * (Pf.length - 1))) = true := by
  decide +kernel
theorem one_eq : oneK = 1 :: List.replicate {d - 1} 0 := by decide +kernel
theorem xg_eq : xg = 0 :: 1 :: List.replicate {d - 2} 0 := by decide +kernel
theorem oneL_eq : oneL = oneK ++ List.replicate (Pf.length - 1) 0 := by decide +kernel
theorem shapeL : oneL.length = 2 * (Pf.length - 1) ∧ s0n.length = 2 * (Pf.length - 1) := by decide +kernel
theorem r_eq : nth gens 4 [] = r5 ++ List.replicate (Pf.length - 1) 0 := by decide +kernel
theorem s0n_eq : s0n = kMul Pf (fadd (fsmul (2 * kR) oneK) r5) xg ++ List.replicate (Pf.length - 1) 0 := by
  decide +kernel
theorem dp_pos : ksgn sqb Dp = some 1 := by decide +kernel
theorem r5_sq : kMul Pf r5 r5 = fsmul (5 * kR * kR) oneK := by decide +kernel
theorem r5_pos : ksgn sqb r5 = some 1 := by decide +kernel
theorem head : headOk oneL gens tab = true := by decide +kernel
theorem ntab : tab.length = {len(rows)} := by decide +kernel
theorem lK_pos : 0 < lK := by decide +kernel
theorem kR_pos : 0 < kR := by decide +kernel
theorem Mw_pos : 0 < Mw := by decide +kernel
theorem W_pos : lsg (nth gens 3 []) = some 1 := by decide +kernel
theorem qbox : ∀ i < 3,
    lsg (fadd (fsmul XS.D (nth gens i [])) (fsmul (-(nth XS.qlo i 0)) (nth gens 3 []))) = some 1 ∧
    lsg (fadd (fsmul (nth XS.qhi i 0) (nth gens 3 [])) (fsmul (-XS.D) (nth gens i []))) = some 1 := by
  decide +kernel
theorem sbox :
    lsg (fadd (fsmul XS.D s0n) (fsmul (-({S2} * nth XS.qlo 3 0)) oneL)) = some 1 ∧
    lsg (fadd (fsmul ({S2} * nth XS.qhi 3 0) oneL) (fsmul (-XS.D) s0n)) = some 1 := by
  decide +kernel
theorem wl_eq : WlS = [{'[' + ', '.join(f'({k}, {cb})' for k, cb in zip(WS, CB)) + ']'}] := by decide +kernel
theorem eta_eq : etaS = 1 := by decide +kernel
theorem wsg :
    {wchk} := by
  decide +kernel
theorem ps_eq : Pe.ps = [5] := by decide +kernel
theorem ncand : candsS.length = 4 := by decide +kernel

end PackLean.A12.Test.DodDodKZ
""", encoding='utf8')
for i in range(4):
    (OUT / f'DodDodKE{i}.lean').write_text(hdr + IMPZ + f"""
/-! A14 stage 2: `Φ_k(p*) = 0` in `L` for dodindod candidate {i} (`nth candsS {i}`), by the table. -/

namespace PackLean.A12.Test.DodDodKE{i}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem wf : wfB (F0P Pe (nth candsS {i} cd0)) = true ∧ wfB (GP Pe (nth candsS {i} cd0)) = true := by
  decide +kernel

theorem ez : eZeroT (lmul Pf Dp) (lzero Pf)
    {ZL} tab kR 4 {S2} s0n
    (F0P Pe (nth candsS {i} cd0)) (GP Pe (nth candsS {i} cd0)) = true := by
  decide +kernel

end PackLean.A12.Test.DodDodKE{i}
""", encoding='utf8')
for i in range(3):
    (OUT / f'DodDodKG{i}.lean').write_text(hdr + IMPZ + f"""
/-! A14 stage 2: gradZero on axis {i} for the W group 0 of dodindod with the weights `ω_k = omL[k]` (elements of
`L`), by the table (`gradZeroTW` on the list `wFs`, the form of `NearS.kside_w`). -/

namespace PackLean.A12.Test.DodDodKG{i}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gz : gradZeroTW (lmul Pf Dp) (lzero Pf)
    {ZL} tab kR 4 {S2} s0n {i}
    (wFs Pe candsS (fun k => nth omL k []) (nth WlS 0 [])) = true := by
  decide +kernel

end PackLean.A12.Test.DodDodKG{i}
""", encoding='utf8')
print('wrote DodDodKD, KZ, KE0 to KE3, KG0 to KG2 and the table chunks')


def chain(i):
    nm, lo, n = chunks[i]
    if i == len(chunks) - 1:
        return f'DodDodKT.{nm}.ok'
    rest = sum(c[2] for c in chunks[i + 1:])
    return f'(rowsOk_add _ _ _ {lo} {n} {rest} DodDodKT.{nm}.ok {chain(i + 1)})'


(OUT / 'DodDodKRows.lean').write_text(hdr + '\n'.join(f'import PackLean.A12.Test.DodDodKT.{c[0]}' for c in chunks) + f"""
import PackLean.A12.Test.DodDodKZ

/-! A14 stage 2: the table of dodindod, all rows (the segments `DodDodKT.R*` joined). -/

namespace PackLean.A12.Test.DodDodKRows
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.DodDodKD

set_option maxRecDepth 100000

theorem rows : rowsOk (lmul Pf Dp) gens tab 1 (tab.length - 1) = true := by
  rw [DodDodKZ.ntab]
  exact {chain(0)}

end PackLean.A12.Test.DodDodKRows
""", encoding='utf8')
KDM = 'PackLean.A12.Test.DodDodKD'
items = ['PackLean.A12.LExt:' + KDM] + [KDM + ':' + m for m in
    ['PackLean.A12.Test.DodDodKZ'] + [f'PackLean.A12.Test.DodDodKT.{c[0]}' for c in chunks] +
    [f'PackLean.A12.Test.DodDodKE{i}' for i in range(4)] + [f'PackLean.A12.Test.DodDodKG{i}' for i in range(3)]]
(ROOT / 'lean' / 'tools' / 'a12' / 'kz_doddod_items.txt').write_text('\n'.join(items) + '\n', encoding='utf8')
print('targets', len(items), '(lean/tools/a12/kz_doddod_items.txt)')
