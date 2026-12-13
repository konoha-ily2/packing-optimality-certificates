"""A14: write the K side of octinoct (the 2 candidates with Φ_k(p*) = 0, 3 axes of gradZero, and the signs of the boxes for p* and S₀) in the form of A12.KTab and KGrad.

K = ℤ[y]/(g), where g is f6_octinoct_poly (degree 20, leading coefficient 36864) made monic with γ = l·s₀ (l is the smallest positive integer
that makes g integral). L = K[√2] (`LS` in A12/LExt.lean; an element is u ++ v with value u + √2 v).
The rotation quaternion (1, a, b, c) is an element of K (v in field.json is empty), so the generators U₀, U₁, U₂, W are in K (u ++ 0 in L),
and r = 0 ++ 1 (value √2, k = 1). S₀ = s₀/√2 = √2 γ/(2 l), so s0n = r·x = 0 ++ x and the value is 2l·S₀ (s₂ = 2l).

The coefficients of F0P and GP are the output of a Lean #eval (lean/tools/a12/octoct_fg_dump.txt, Scratch/OctOctFGDump.lean).
Here we replay Lean's kMul, lmul, tEval, eZeroT, gradZeroT, ksgn and qsgn in Python, check the zeros and signs, and then write the files.

Usage: python -X utf8 lean/tools/a12/gen_kz_octoct.py [--dry]
Output: lean/PackLean/A12/Test/OctOctKD.lean (data), OctOctKT/R00... (row chunks of the table), OctOctKZ.lean (zeros and signs),
      OctOctKE0 and OctOctKE1 (Φ = 0), OctOctKG0 to OctOctKG2 (gradZero), OctOctK.lean (real-number statement kside)
"""
import ast, json, re, sys
from fractions import Fraction as Fr
from math import gcd
from functools import reduce
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parents[3]
GO = ROOT / 'pp' / 'global_opt'
OUT = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test'
CH = 10  # row chunk size of the table (10 lmul calls)
DRY = '--dry' in sys.argv

fld = json.load(open(GO / 'f6' / 'f6_octinoct_field.json', encoding='utf8'))
pj = json.load(open(GO / 'f6' / 'f6_octinoct_poly.json', encoding='utf8'))
cf = pj['coeffs_low_to_high']
P0 = [int(c) for c in (ast.literal_eval(cf) if isinstance(cf, str) else cf)]
d = len(P0) - 1
assert d == 20
# γ = l s₀: g(y) = Σ c_i l^(d−i) y^i / c_d
lead = P0[-1]
lK = next(l for l in range(1, lead + 1) if all((P0[i] * l ** (d - i)) % lead == 0 for i in range(d + 1)))
Pf = [P0[i] * lK ** (d - i) // lead for i in range(d + 1)]
assert Pf[-1] == 1
print('l =', lK, ' max digits of monic coefficients', max(len(str(abs(c))) for c in Pf))
QH = [int(c) for c in json.load(open(GO / 'd44_rhat.json', encoding='utf8'))['octinoct']['q_num']]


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
D2 = fsmul(2, ONE)


def lmul(a, b):  # A12.lmul Pf D2
    u1, v1, u2, v2 = a[:d], a[d:], b[:d], b[d:]
    return fadd(kMul(u1, u2), kMul(D2, kMul(v1, v2))) + fadd(kMul(u1, v2), kMul(u2, v1))


def js(e):
    return ast.literal_eval(e) if isinstance(e, str) else e


def elemK(name):
    e = fld['elems'][name]
    u, v = js(e['u']), js(e['v'])
    assert [int(c) for c in v['num_low_to_high']] in ([], [0] * len(v['num_low_to_high'])), name
    return [int(c) for c in u['num_low_to_high']], int(u['den'])


# x = γ/l: Σ n_i x^i / den = Σ n_i l^(d−1−i) γ^i / (den l^(d−1))
(an, ad), (bn, bd), (cn, cd) = elemK('a'), elemK('b'), elemK('c')
den = ad * bd * cd // gcd(ad, bd) // gcd(ad * bd // gcd(ad, bd), cd)
assert den % ad == 0 and den % bd == 0 and den % cd == 0
conv = lambda n, dn: [c * (den // dn) * lK ** (d - 1 - i) for i, c in enumerate(upPad(d, n))]
Q = [upPad(d, [den * lK ** (d - 1)]), conv(an, ad), conv(bn, bd), conv(cn, cd)]  # q = [1, a, b, c] (denominators cleared)
g0 = reduce(gcd, [abs(x) for v in Q for x in v])
Q = [[x // g0 for x in v] for v in Q]
h0, h1, h2, h3 = QH[0], -QH[1], -QH[2], -QH[3]
w1, x1, y1, z1 = Q
lin = lambda *ts: [sum(c * v[i] for c, v in ts) for i in range(d)]
W = lin((h0, w1), (-h1, x1), (-h2, y1), (-h3, z1))
U0 = lin((h1, w1), (h0, x1), (h3, y1), (-h2, z1))
U1 = lin((h2, w1), (h0, y1), (h1, z1), (-h3, x1))
U2 = lin((h3, w1), (h0, z1), (h2, x1), (-h1, y1))

# ---- Bracketing of γ and signs
mp.mp.dps = 2000
fpoly = lambda t: sum(mp.mpf(c) * t ** i for i, c in enumerate(Pf))
gam = mp.findroot(fpoly, mp.mpf(pj['s_60']) * lK)
B = 4000
DG = 2 ** B
gl = int(mp.floor(gam * DG)) - 1
gh = gl + 2


def fsign(num, den):
    v = sum(Fr(c) * Fr(num, den) ** i for i, c in enumerate(Pf))
    return (v > 0) - (v < 0)


assert fsign(gl, DG) * fsign(gh, DG) < 0
KB = 3600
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


def comb(a, b, c):  # A9q.Tower.comb
    if b == 0: return a
    if a == 0: return b
    if a == b: return a
    return a * c


def qsgn(u, v):
    a, b = ksgn(u), ksgn(v)
    if a is None or b is None: return None
    if b == 0 or a == 0 or a == b: return comb(a, b, 0)
    c = ksgn(fadd(kMul(u, u), fsmul(-1, kMul(D2, kMul(v, v)))))
    return None if c is None else comb(a, b, c)


if ksgn(W) == -1:
    W, U0, U1, U2 = [fsmul(-1, v) for v in (W, U0, U1, U2)]
assert ksgn(W) == 1
GK = [U0, U1, U2, W]
GENS = [g + ZERO for g in GK] + [ZERO + ONE]
ONEL = ONE + ZERO
ZEROL = ZERO + ZERO
S0N = ZERO + XG
assert lmul(GENS[4], XG + ZERO) == S0N
s2 = 2 * lK

# Numerical value of p* (compare with pstar_500 in octoct_near_consts.json)
val = lambda c: sum(mp.mpf(x) * gam ** i for i, x in enumerate(c))
cons = json.load(open(ROOT / 'lean' / 'tools' / 'a12' / 'octoct_near_consts.json', encoding='utf8'))
pst = [val(U) / val(W) for U in (U0, U1, U2)]
for i in range(3):
    assert abs(pst[i] - mp.mpf(cons['pstar_500'][i])) < mp.mpf(10) ** (-450), (i, pst[i])
print('p* agrees with the value in octoct_near_consts.json to 450 digits')

# ---- Table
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
print('table rows', len(rows), ' max digits', max(len(str(abs(x))) for r in rows for x in r[3]))


def findRow(v):
    for r in rows:
        if r[0] == v: return r[3]
    return None


def tEval(p, k=1, dd=4):
    z = list(ZEROL)
    for m, c in reversed(p):
        assert sum(m) <= dd
        t0 = findRow(m + [dd - sum(m), 0]); t1 = findRow(m + [dd - sum(m), 1])
        c0 = c[0] if c else 0; c1 = c[1] if len(c) > 1 else 0
        z = fadd(z, fadd(fsmul(k * c0, t0), fsmul(c1, t1)))
    return z


def pder(i, p):  # NearS.pder
    out = []
    for m, c in p:
        if m[i] == 0: continue
        m2 = list(m); m2[i] -= 1
        out.append((m2, fsmul(m[i], c)))
    return out


# ---- F0P, GP (Lean #eval)
txt = (ROOT / 'lean' / 'tools' / 'a12' / 'octoct_fg_dump.txt').read_text(encoding='utf8')
assert txt.startswith('ps [2]')
txt = txt[txt.index('\n') + 1:].strip().replace('(', '[').replace(')', ']')
polys = ast.literal_eval(txt)
assert len(polys) == 2
assert all(len(m) == 3 and len(c) == 2 for F, G in polys for m, c in F + G)

lz = lambda z: all(x == 0 for x in z)
for ci, (F, G) in enumerate(polys):
    z = fadd(fsmul(s2, tEval(F)), fsmul(-1, lmul(S0N, tEval(G))))
    assert lz(z), ('not 0', ci)
print('eZeroT zero verified for both candidates')
WGT = [(0, 1), (1, 1)]
for i in range(3):
    z = list(ZEROL)
    for k, c in reversed(WGT):
        F, G = polys[k]
        z = fadd(z, fsmul(c, fadd(fsmul(s2, tEval(pder(i, F))), fsmul(-1, lmul(S0N, tEval(pder(i, G)))))))
    assert lz(z), ('gradZero is not 0', i)
    # Control: changing the weights by 1 gives a nonzero value (point 6 of design 16.4)
    F, G = polys[0]
    z2 = fadd(z, fadd(fsmul(s2, tEval(pder(i, F))), fsmul(-1, lmul(S0N, tEval(pder(i, G))))))
    print('  axis', i, ' control (weights (2, 1)) is 0:', lz(z2))
print('gradZero (weights 1, 1) verified on all 3 axes')

# Boxes of the near region (same values as OctOctNearS.XS)
DN, qlo, qhi = int(cons['D']), [int(x) for x in cons['qlo']], [int(x) for x in cons['qhi']]
src = (OUT / 'OctOctNearS.lean').read_text(encoding='utf8')
mX = re.search(r'def XS : SC := \{ D := (\d+), qlo := (\[[^\]]*\]), qhi := (\[[^\]]*\])', src)
assert (int(mX.group(1)), ast.literal_eval(mX.group(2)), ast.literal_eval(mX.group(3))) == (DN, qlo, qhi)
sg = []
for i, U in enumerate([U0, U1, U2]):
    sg += [ksgn(fadd(fsmul(DN, U), fsmul(-qlo[i], W))), ksgn(fadd(fsmul(qhi[i], W), fsmul(-DN, U)))]
# S₀: D·s0n − s₂·qlo₃ = (−s₂ qlo₃) + √2 (D x) > 0, s₂·qhi₃ − D·s0n = (s₂ qhi₃) + √2 (−D x) > 0
sg += [qsgn(fsmul(-(s2 * qlo[3]), ONE), fsmul(DN, XG)), qsgn(fsmul(s2 * qhi[3], ONE), fsmul(-DN, XG))]
print('signs W', ksgn(W), ' box', sg)
assert all(s == 1 for s in sg)
if DRY:
    sys.exit(0)

# ---- Output
L = lambda a: '[' + ', '.join(str(x) for x in a) + ']'
hdr = '-- Generated by lean/tools/a12/gen_kz_octoct.py (A14). Do not edit.\n'
data = hdr + f'''import PackLean.A12.KTab
import PackLean.A12.LExt

/-! # A14: the data of `K` and `L = K[√2]` for octinoct (`f` of degree 20, the table of `U^m W^(4−|m|)` and its `r` multiples)

`Pf` is the monic polynomial of `γ = lK · s₀` (`f6_octinoct_poly` rescaled).  `gK = [U₀, U₁, U₂, W]` in `K`:
`W + U₀ i + U₁ j + U₂ k = q · conj q̂` (`q` with its denominator cleared); `gens = gK ++ 0` and `r = 0 ++ 1` (value
`√2`) in `L`.  `s0n = 0 ++ x` (value `√2 γ = 2 lK · S₀`, `S₀ = s₀ / √2`).  `sqb` brackets `2^{KB} γ^i` from
`γ ∈ [gl / 2^{B}, gh / 2^{B}]`. -/

namespace PackLean.A12.Test.OctOctKD
open PackLean.A12 PackLean.A12.KTab

set_option maxRecDepth 100000

def Pf : UP := {L(Pf)}
def lK : Int := {lK}
def gl : Int := {gl}
def gh : Int := {gh}
def DG : Int := 2 ^ {B}
def oneK : List Int := {L(ONE)}
def xg : List Int := {L(XG)}
def D2 : List Int := {L(D2)}
def oneL : List Int := {L(ONEL)}
def gK : List (List Int) := [
  {(',' + chr(10) + '  ').join(L(g) for g in GK)}]
def gens : List (List Int) := [
  {(',' + chr(10) + '  ').join(L(g) for g in GENS)}]
def s0n : List Int := {L(S0N)}
def sqb : List (Int × Int) := [{', '.join(f'({a}, {b})' for a, b in sqb)}]

def tab : List TRow := [
  {(',' + chr(10) + '  ').join(f'⟨{L(v)}, {j}, {g}, {L(e)}⟩' for v, j, g, e in rows)}]

end PackLean.A12.Test.OctOctKD
'''
(OUT / 'OctOctKD.lean').write_text(data, encoding='utf8')
TD = OUT / 'OctOctKT'
TD.mkdir(exist_ok=True)
for old in TD.glob('R*.lean'): old.unlink()
chunks = []
lo = 1
while lo < len(rows):
    n = min(CH, len(rows) - lo)
    nm = f'R{len(chunks):02d}'
    chunks.append((nm, lo, n))
    (TD / f'{nm}.lean').write_text(hdr + f'''import PackLean.A12.Test.OctOctKD

/-! A14: rows {lo}–{lo + n - 1} of the octinoct table (each one `lmul`). -/

namespace PackLean.A12.Test.OctOctKT.{nm}
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.OctOctKD

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ok : rowsOk (lmul Pf D2) gens tab {lo} {n} = true := by decide +kernel

end PackLean.A12.Test.OctOctKT.{nm}
''', encoding='utf8')
    lo += n
print('table chunks', len(chunks), 'files')
json.dump({'chunks': chunks, 'nrows': len(rows), 'lK': lK, 'B': B, 'KB': KB},
          open(TD / 'meta.json', 'w', encoding='utf8'))

OPEN = '''open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.Test.OctOctKD PackLean.A12.NearX
open PackLean.D28 (fadd fsmul nth)
open PackLean.A12.Test.OctOctNearS (XS candsS)
open PackLean.P1k.OctOctEq.PEq (Pe)
'''
IMPZ = '''import PackLean.A12.Test.OctOctKD
import PackLean.A12.Test.OctOctNearS
import PackLean.A12.NearQxSound
import PackLean.A12.KGrad
'''
(OUT / 'OctOctKZ.lean').write_text(hdr + IMPZ + f'''
/-! A14: the checks of `K` and `L` for octinoct other than the table and the zero tests: `Pf` monic with a root in
`[gl, gh] / 2^{B}`, the bracket `sqb`, the shapes of the generators, the head row, the signs of `W` and of the box of
`(p*, S₀)` (`p*` in `K` by `ksgn`, `S₀` in `L` by `qsgn`). -/

namespace PackLean.A12.Test.OctOctKZ
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem monic : monicOk Pf = true := by decide +kernel
theorem root : rootOk Pf gl gh DG = true := by decide +kernel
theorem sqb_len : sqb.length = Pf.length - 1 := by decide +kernel
theorem brk : brkOkK sqb gl gh DG {KB} = true := by decide +kernel
theorem pf_len : Pf.length - 1 = {d} := by decide +kernel
theorem shape : gens.length = 5 ∧ (gens.all (fun g => g.length == 2 * (Pf.length - 1))) = true ∧
    (gK.all (fun g => g.length == Pf.length - 1)) = true ∧ oneK.length = Pf.length - 1 ∧
    xg.length = Pf.length - 1 ∧ D2.length = Pf.length - 1 := by decide +kernel
theorem one_eq : oneK = 1 :: List.replicate {d - 1} 0 := by decide +kernel
theorem xg_eq : xg = 0 :: 1 :: List.replicate {d - 2} 0 := by decide +kernel
theorem d2_eq : D2 = 2 :: List.replicate {d - 1} 0 := by decide +kernel
theorem oneL_eq : oneL = oneK ++ List.replicate (Pf.length - 1) 0 := by decide +kernel
theorem shapeL : oneL.length = 2 * (Pf.length - 1) ∧ s0n.length = 2 * (Pf.length - 1) := by decide +kernel
theorem gens_eq : ∀ i < 4, nth gens i [] = nth gK i [] ++ List.replicate (Pf.length - 1) 0 := by decide +kernel
theorem r_eq : nth gens 4 [] = List.replicate (Pf.length - 1) 0 ++ oneK := by decide +kernel
theorem s0n_eq : s0n = List.replicate (Pf.length - 1) 0 ++ xg := by decide +kernel
theorem head : headOk oneL gens tab = true := by decide +kernel
theorem ntab : tab.length = {len(rows)} := by decide +kernel
theorem lK_pos : 0 < lK := by decide +kernel
theorem W_pos : ksgn sqb (nth gK 3 []) = some 1 := by decide +kernel
theorem qbox : ∀ i < 3,
    ksgn sqb (fadd (fsmul XS.D (nth gK i [])) (fsmul (-(nth XS.qlo i 0)) (nth gK 3 []))) = some 1 ∧
    ksgn sqb (fadd (fsmul (nth XS.qhi i 0) (nth gK 3 [])) (fsmul (-XS.D) (nth gK i []))) = some 1 := by
  decide +kernel
theorem sbox :
    qsgn (kMul Pf) (ksgn sqb) D2 (fsmul (-(2 * lK * nth XS.qlo 3 0)) oneK) (fsmul XS.D xg) = some 1 ∧
    qsgn (kMul Pf) (ksgn sqb) D2 (fsmul (2 * lK * nth XS.qhi 3 0) oneK) (fsmul (-XS.D) xg) = some 1 := by
  decide +kernel
theorem ps_eq : Pe.ps = [2] := by decide +kernel
theorem ncand : candsS.length = 2 := by decide +kernel

end PackLean.A12.Test.OctOctKZ
''', encoding='utf8')
for i in range(2):
    (OUT / f'OctOctKE{i}.lean').write_text(hdr + IMPZ + f'''
/-! A14: `Φ_k(p*) = 0` in `L` for octinoct candidate {i} (`nth candsS {i}`), by the table. -/

namespace PackLean.A12.Test.OctOctKE{i}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem wf : wfB (F0P Pe (nth candsS {i} cd0)) = true ∧ wfB (GP Pe (nth candsS {i} cd0)) = true := by
  decide +kernel

theorem ez : eZeroT (lmul Pf D2) (lzero Pf)
    (List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0) tab 1 4 (2 * lK) s0n
    (F0P Pe (nth candsS {i} cd0)) (GP Pe (nth candsS {i} cd0)) = true := by
  decide +kernel

end PackLean.A12.Test.OctOctKE{i}
''', encoding='utf8')
FS = '[' + ', '.join(f'({c}, F0P Pe (nth candsS {k} cd0), GP Pe (nth candsS {k} cd0))' for k, c in WGT) + ']'
for i in range(3):
    (OUT / f'OctOctKG{i}.lean').write_text(hdr + IMPZ + f'''
/-! A14: gradZero on axis {i} for the W group `[(0, 1), (1, 1)]` of octinoct, in `L` by the table. -/

namespace PackLean.A12.Test.OctOctKG{i}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gz : gradZeroT (lmul Pf D2) (lzero Pf)
    (List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0) tab 1 4 (2 * lK) s0n {i}
    {FS} = true := by
  decide +kernel

end PackLean.A12.Test.OctOctKG{i}
''', encoding='utf8')
print('wrote OctOctKD, KZ, KE0 to KE1, KG0 to KG2 and the table chunks')


def chain(i):
    nm, lo, n = chunks[i]
    if i == len(chunks) - 1:
        return f'OctOctKT.{nm}.ok'
    rest = sum(c[2] for c in chunks[i + 1:])
    return f'(rowsOk_add _ _ _ {lo} {n} {rest} OctOctKT.{nm}.ok {chain(i + 1)})'


(OUT / 'OctOctKRows.lean').write_text(hdr + '\n'.join(f'import PackLean.A12.Test.OctOctKT.{c[0]}' for c in chunks) + f'''
import PackLean.A12.Test.OctOctKZ

/-! A14: the table of octinoct, all rows (the segments `OctOctKT.R*` joined). -/

namespace PackLean.A12.Test.OctOctKRows
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.OctOctKD

set_option maxRecDepth 100000

theorem rows : rowsOk (lmul Pf D2) gens tab 1 (tab.length - 1) = true := by
  rw [OctOctKZ.ntab]
  exact {chain(0)}

end PackLean.A12.Test.OctOctKRows
''', encoding='utf8')
KDM = 'PackLean.A12.Test.OctOctKD'
items = ['PackLean.A12.LExt', 'PackLean.A12.LExt:' + KDM] + [KDM + ':' + m for m in
    ['PackLean.A12.Test.OctOctKZ'] + [f'PackLean.A12.Test.OctOctKT.{c[0]}' for c in chunks] +
    [f'PackLean.A12.Test.OctOctKE{i}' for i in range(2)] + [f'PackLean.A12.Test.OctOctKG{i}' for i in range(3)]]
(ROOT / 'lean' / 'tools' / 'a12' / 'kz_octoct_items.txt').write_text('\n'.join(items) + '\n', encoding='utf8')
print('targets', len(items), '(lean/tools/a12/kz_octoct_items.txt)')
