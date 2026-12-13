"""A12 stage 4: write the K side of cubindod (the 4 candidates with Φ_k(p*) = 0, and the signs of the boxes for p* and S₀) in the form of A12.KTab.

K = ℤ[x]/(f), where f is f6_cubindod_minpoly (monic, degree 32) and γ = s₀ (a root of f in [gl/2^B, gh/2^B]).
The generators are gens = [U₀, U₁, U₂, W, r]: W + U₀i + U₁j + U₂k = (q with denominators cleared)·conj(q̂) (q̂ is the integer vector d44_rhat;
the product has rational coefficients, so no product in K is needed), and r = the numerator of r5 (value k·√5, k = the denominator of r5).
The table is U₀^m₀ U₁^m₁ U₂^m₂ W^(4−|m|) and r times it (35 + 35 rows, plus the rows of lower degree on the way).
S₀ = φ³/2·γ = (2 + √5)/2·γ, so s0' = (2k·1 + r)·x and the value is 2k·S₀ (s₂ = 2k).

The coefficients of F0P and GP are the output of a Lean #eval (lean/tools/a12/cubdod_fg_dump.txt, extracted once by #eval in stage 4).
Here we replay Lean's kMul, tEval, eZeroT and ksgn in Python, check the zeros and signs, and then write the files.

Usage: python -X utf8 lean/tools/a12/gen_kz_cubdod.py
Output: lean/PackLean/A12/Test/CubDodKD.lean (data), CubDodKT/R00... (row chunks of the table), CubDodKZ.lean (zeros and signs)
"""
import ast, json, re, sys
from fractions import Fraction as Fr
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parents[3]
GO = ROOT / 'pp' / 'global_opt'
OUT = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test'
CH = 10  # row chunk size of the table (10 kMul calls)

fld = json.load(open(GO / 'f6' / 'f6_cubindod_field.json', encoding='utf8'))
Pf = [int(c) for c in json.load(open(GO / 'f6' / 'f6_cubindod_minpoly.json', encoding='utf8'))['coeffs_low_to_high']]
assert Pf[-1] == 1
d = len(Pf) - 1
QH = [int(c) for c in json.load(open(GO / 'd44_rhat.json', encoding='utf8'))['cubindod']['q_num']]


# ---- Integer arithmetic as in Lean (same as gen_t2_cubdod.py)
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


def elem(name):
    e = fld['elems'][name]
    return [int(c) for c in ast.literal_eval(e['num_low_to_high'])] if isinstance(e['num_low_to_high'], str) else [int(c) for c in e['num_low_to_high']], int(e['den'])


(an, ad), (bn, bd), (cn, cd) = elem('a'), elem('b'), elem('c')
assert ad == bd == cd
Q = [upPad(d, [ad]), upPad(d, an), upPad(d, bn), upPad(d, cn)]  # q = [1, a, b, c] (denominators cleared)
r5n, kk = elem('r5')
r5n = upPad(d, r5n)
qh = QH
# conj(q̂) = [h0, −h1, −h2, −h3], q ⊗ conj(q̂) (same formula as qmul in gen_near_cubdod.py, integer coefficients)
h0, h1, h2, h3 = qh[0], -qh[1], -qh[2], -qh[3]
w1, x1, y1, z1 = Q
lin = lambda *ts: [sum(c * v[i] for c, v in ts) for i in range(d)]
W = lin((h0, w1), (-h1, x1), (-h2, y1), (-h3, z1))
U0 = lin((h1, w1), (h0, x1), (h3, y1), (-h2, z1))
U1 = lin((h2, w1), (h0, y1), (h1, z1), (-h3, x1))
U2 = lin((h3, w1), (h0, z1), (h2, x1), (-h1, y1))
GENS = [U0, U1, U2, W, r5n]

# ---- Table
rows = [([0, 0, 0, 0, 0], 0, 0, ONE)]
idx = {(0, 0, 0, 0, 0): 0}
for t in range(1, 5):
    vs = sorted({tuple(v) for v in [[a, b, c, t - a - b - c, 0] for a in range(t + 1) for b in range(t + 1 - a) for c in range(t + 1 - a - b)]}, reverse=True)
    for v in vs:
        g = next(i for i in range(4) if v[i] > 0)
        par = list(v); par[g] -= 1
        j = idx[tuple(par)]
        rows.append((list(v), j, g, kMul(rows[j][3], GENS[g])))
        idx[tuple(v)] = len(rows) - 1
for v in [k for k in list(idx) if sum(k[:4]) == 4]:
    j = idx[v]
    v2 = list(v); v2[4] = 1
    rows.append((v2, j, 4, kMul(rows[j][3], r5n)))
    idx[tuple(v2)] = len(rows) - 1
print('table rows', len(rows), ' max digits', max(len(str(abs(x))) for r in rows for x in r[3]))


def findRow(v):
    for r in rows:
        if r[0] == v: return r[3]
    return None


def tEval(p, k, dd=4):
    z = list(ZERO)
    for m, c in reversed(p):          # Lean folds from the right (tEval z (e :: p) = fadd (tEval p) term). The value is the same
        assert sum(m) <= dd
        t0 = findRow(m + [dd - sum(m), 0]); t1 = findRow(m + [dd - sum(m), 1])
        c0 = c[0] if c else 0; c1 = c[1] if len(c) > 1 else 0
        z = fadd(z, fadd(fsmul(k * c0, t0), fsmul(c1, t1)))
    return z


# ---- F0P, GP (Lean #eval)
txt = (ROOT / 'lean' / 'tools' / 'a12' / 'cubdod_fg_dump.txt').read_text(encoding='utf8')
txt = txt[txt.index('['):].strip().replace('(', '[').replace(')', ']')
polys = ast.literal_eval(txt)
assert len(polys) == 4

s2 = 2 * kk
s0n = kMul(fadd(fsmul(2 * kk, ONE), r5n), XG)
for ci, (F, G) in enumerate(polys):
    zf, zg = tEval(F, kk), tEval(G, kk)
    z = fadd(fsmul(s2, zf), fsmul(-1, kMul(s0n, zg)))
    assert all(x == 0 for x in z), ('not 0', ci)
print('eZeroT zero verified for all 4 candidates')
assert all(x == 0 for x in fadd(kMul(r5n, r5n), fsmul(-5 * kk * kk, ONE)))

# ---- Bracketing of γ and signs
mp.mp.dps = 2000
fpoly = lambda t: sum(mp.mpf(c) * t ** i for i, c in enumerate(Pf))
g0 = mp.findroot(fpoly, mp.mpf('0.91554385317939944916'))
B = 4000
DG = 2 ** B
gl = int(mp.floor(g0 * DG)) - 1
gh = gl + 2


def fsign(num, den):  # sign of f(num/den) (exact)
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


# Boxes of the near region (same values as the output of gen_near_cubdod.py)
src = (OUT / 'CubDodNear.lean').read_text(encoding='utf8')
mX = re.search(r'def X : NearC := \{ D := (\d+), qlo := (\[[^\]]*\]), qhi := (\[[^\]]*\])', src)
DN, qlo, qhi = int(mX.group(1)), ast.literal_eval(mX.group(2)), ast.literal_eval(mX.group(3))
sW = ksgn(W)
assert sW in (1, -1), sW
SIGNS = {'r5': ksgn(r5n), 'W': sW}
boxes = []
for i, U in enumerate([U0, U1, U2]):
    e1 = fadd(fsmul(DN, U), fsmul(-qlo[i], W))   # (D U − qlo W)/W ≥ 0
    e2 = fadd(fsmul(qhi[i], W), fsmul(-DN, U))
    boxes += [e1, e2]
e1 = fadd(fsmul(DN, s0n), fsmul(-s2 * qlo[3], ONE))
e2 = fadd(fsmul(s2 * qhi[3], ONE), fsmul(-DN, s0n))
sg = [ksgn(e) for e in boxes] + [ksgn(e1), ksgn(e2)]
print('signs r5', SIGNS['r5'], ' W', sW, ' box', sg)
assert SIGNS['r5'] == 1 and all(s == sW for s in sg[:6]) and sg[6] == 1 and sg[7] == 1

# ---- Output
L = lambda a: '[' + ', '.join(str(x) for x in a) + ']'
hdr = '-- Generated by lean/tools/a12/gen_kz_cubdod.py (A12 stage 4). Do not edit.\n'
data = hdr + f'''import PackLean.A12.KTab
import PackLean.A12.Brk

/-! # A12 stage 4: the data of `K` for cubindod (`f` of degree 32, the table of `U^m W^(4−|m|)` and its `r` multiples)

`gens = [U₀, U₁, U₂, W, r]`: `W + U₀ i + U₁ j + U₂ k = q · conj q̂` (`q` with its denominator cleared), `r` the
numerator of `√5` in `K` (value `k5 · √5`).  `s0n = (2 k5 + r) · x` (value `2 k5 · S₀`).  `sqb` brackets
`2^{KB} γ^i` from `γ ∈ [gl / 2^{B}, gh / 2^{B}]`. -/

namespace PackLean.A12.Test.CubDodKD
open PackLean.A12 PackLean.A12.KTab

set_option maxRecDepth 100000

def Pf : UP := {L(Pf)}
def k5 : Int := {kk}
def gl : Int := {gl}
def gh : Int := {gh}
def DG : Int := 2 ^ {B}
def oneK : List Int := {L(ONE)}
def xg : List Int := {L(XG)}
def gens : List (List Int) := [
  {(',' + chr(10) + '  ').join(L(g) for g in GENS)}]
def s0n : List Int := {L(s0n)}
def sqb : List (Int × Int) := [{', '.join(f'({a}, {b})' for a, b in sqb)}]

def tab : List TRow := [
  {(',' + chr(10) + '  ').join(f'⟨{L(v)}, {j}, {g}, {L(e)}⟩' for v, j, g, e in rows)}]

end PackLean.A12.Test.CubDodKD
'''
(OUT / 'CubDodKD.lean').write_text(data, encoding='utf8')
TD = OUT / 'CubDodKT'
TD.mkdir(exist_ok=True)
for old in TD.glob('R*.lean'): old.unlink()
chunks = []
lo = 1
while lo < len(rows):
    n = min(CH, len(rows) - lo)
    nm = f'R{len(chunks):02d}'
    chunks.append((nm, lo, n))
    (TD / f'{nm}.lean').write_text(hdr + f'''import PackLean.A12.Test.CubDodKD

/-! A12 stage 4: rows {lo}–{lo + n - 1} of the cubindod table (each one `kMul`). -/

namespace PackLean.A12.Test.CubDodKT.{nm}
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.CubDodKD

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ok : rowsOk (kMul Pf) gens tab {lo} {n} = true := by decide +kernel

end PackLean.A12.Test.CubDodKT.{nm}
''', encoding='utf8')
    lo += n
print('table chunks', len(chunks), 'files')
json.dump({'chunks': chunks, 'nrows': len(rows), 'sW': sW, 'qlo': qlo, 'qhi': qhi, 'DN': DN, 'B': B, 'KB': KB},
          open(OUT / 'CubDodKT' / 'meta.json', 'w', encoding='utf8'))

# ---- Checks of zeros and signs (Bool on the K side, one at a time with decide +kernel)
OPEN = '''open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.CubDodKD PackLean.A12.NearX
open PackLean.D28 (fadd fsmul nth)
open PackLean.P1k.CubDodEq.PEq (Pe)
'''
(OUT / 'CubDodKZ.lean').write_text(hdr + f'''import PackLean.A12.Test.CubDodKD
import PackLean.A12.Test.CubDodNear
import PackLean.A12.NearQxSound

/-! A12 stage 4: the checks of `K` for cubindod other than the table and the zero tests: `f` monic with a root in
`[gl, gh] / 2^{B}`, the bracket `sqb`, the head row, `r² = 5 k5²`, the signs of `r`, `W` and of the box of `(p*, S₀)`. -/

namespace PackLean.A12.Test.CubDodKZ
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem monic : monicOk Pf = true := by decide +kernel
theorem root : rootOk Pf gl gh DG = true := by decide +kernel
theorem sqb_len : sqb.length = Pf.length - 1 := by decide +kernel
theorem brk : brkOkK sqb gl gh DG {KB} = true := by decide +kernel
theorem shape : gens.length = 5 ∧ (gens.all (fun g => g.length == Pf.length - 1)) = true ∧ oneK.length = Pf.length - 1 ∧
    xg.length = Pf.length - 1 ∧ s0n.length = Pf.length - 1 := by decide +kernel
theorem one_eq : oneK = 1 :: List.replicate 31 0 := by decide +kernel
theorem xg_eq : xg = 0 :: 1 :: List.replicate 30 0 := by decide +kernel
theorem head : headOk oneK gens tab = true := by decide +kernel
theorem ntab : tab.length = {len(rows)} := by decide +kernel
theorem r5sq : upIsZero (fadd (kMul Pf (nth gens 4 []) (nth gens 4 [])) (fsmul (-(5 * k5 * k5)) oneK)) = true := by
  decide +kernel
theorem k5_pos : 0 < k5 := by decide +kernel
theorem r5_pos : ksgn sqb (nth gens 4 []) = some 1 := by decide +kernel
theorem W_pos : ksgn sqb (nth gens 3 []) = some 1 := by decide +kernel
theorem s0n_eq : s0n = kMul Pf (fadd (fsmul (2 * k5) oneK) (nth gens 4 [])) xg := by decide +kernel
theorem qbox : ∀ i : Fin 3,
    ksgn sqb (fadd (fsmul CubDodNear.X.D (nth gens i [])) (fsmul (-(nth CubDodNear.X.qlo i 0)) (nth gens 3 []))) = some 1 ∧
    ksgn sqb (fadd (fsmul (nth CubDodNear.X.qhi i 0) (nth gens 3 [])) (fsmul (-CubDodNear.X.D) (nth gens i []))) = some 1 := by
  decide +kernel
theorem sbox :
    ksgn sqb (fadd (fsmul CubDodNear.X.D s0n) (fsmul (-(2 * k5 * nth CubDodNear.X.qlo 3 0)) oneK)) = some 1 ∧
    ksgn sqb (fadd (fsmul (2 * k5 * nth CubDodNear.X.qhi 3 0) oneK) (fsmul (-CubDodNear.X.D) s0n)) = some 1 := by
  decide +kernel
theorem ps_eq : Pe.ps = [5] := by decide +kernel

end PackLean.A12.Test.CubDodKZ
''', encoding='utf8')
for i in range(4):
    (OUT / f'CubDodKE{i}.lean').write_text(hdr + f'''import PackLean.A12.Test.CubDodKD
import PackLean.A12.Test.CubDodNear
import PackLean.A12.NearQxSound

/-! A12 stage 4: `Φ_k(p*) = 0` in `K` for cubindod candidate {i} (`nth cands {i}`), by the table. -/

namespace PackLean.A12.Test.CubDodKE{i}
{OPEN}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem wf : wfB (F0P Pe (nth CubDodNear.cands {i} cd0)) = true ∧ wfB (GP Pe (nth CubDodNear.cands {i} cd0)) = true := by
  decide +kernel

theorem ez : eZeroT (kMul Pf) upIsZero (List.replicate (Pf.length - 1) 0) tab k5 4 (2 * k5) s0n
    (F0P Pe (nth CubDodNear.cands {i} cd0)) (GP Pe (nth CubDodNear.cands {i} cd0)) = true := by
  decide +kernel

end PackLean.A12.Test.CubDodKE{i}
''', encoding='utf8')
print('wrote CubDodKZ.lean and CubDodKE0 to CubDodKE3.lean')

# ---- Summary (real-number statement on the K side)
def chain(i):
    nm, lo, n = chunks[i]
    if i == len(chunks) - 1:
        return f'CubDodKT.{nm}.ok'
    rest = sum(c[2] for c in chunks[i + 1:])
    return f'(rowsOk_add _ _ _ {lo} {n} {rest} CubDodKT.{nm}.ok {chain(i + 1)})'


imps = '\n'.join([f'import PackLean.A12.Test.CubDodKT.{c[0]}' for c in chunks] + [f'import PackLean.A12.Test.CubDodKE{i}' for i in range(4)])
cases = '\n'.join(f'''    · exact eZeroT_spec hone hone1 hg CubDodKZ.shape.1 CubDodKZ.head hrows (k := k5) k5ne ha4 ha3.ne' hzK
        s2ne hs0g hs0v (wf_of_wfB CubDodKE{i}.wf.1) (wf_of_wfB CubDodKE{i}.wf.2) CubDodKE{i}.ez''' for i in range(4))
(OUT / 'CubDodK.lean').write_text(hdr + f'''import PackLean.A12.Test.CubDodKZ
{imps}

/-! # A12 stage 4: the `K` side of the cubindod near region, as real numbers

`γ` a root of `f` in `[gl, gh] / 2^{B}` (`rootOk`), `p* = U / W`, `S₀ = (2 + √5)/2 · γ` (`= φ³/2 · s₀`).  From the
checks of `K` (`CubDodKZ`, the table `CubDodKT`, the zero tests `CubDodKE*`): `(p*, S₀)` is in the `(q, s)` box of
`CubDodNear.X`, and every candidate has `F⁰_k(p*) − S₀ G_k(p*) = 0` (**`kside`**, the hypotheses `hq`, `hs`, `hez`
of `NearX.nearX_main`). -/

set_option maxRecDepth 100000

namespace PackLean.A12.Test.CubDodK
open PackLean.A12 PackLean.A12.KTab PackLean.A12.Test.CubDodKD PackLean.A12.NearX PackLean.A12.Test
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal.PolySemG (pEval)
open PackLean.P1k.CubDodEq.PEq (Pe)

theorem box_lo {D c lo : ℤ} {x : ℝ} (hc : 0 < c)
    (h : 0 < (D : ℝ) * ((c : ℝ) * x) + ((-(c * lo) : ℤ) : ℝ) * 1) : (lo : ℝ) ≤ D * x := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have e : (c : ℝ) * (D * x - lo) = (D : ℝ) * ((c : ℝ) * x) + ((-(c * lo) : ℤ) : ℝ) * 1 := by push_cast; ring
  have := pos_of_mul_pos_right (e ▸ h) hc'.le
  linarith

theorem box_hi {D c hi : ℤ} {x : ℝ} (hc : 0 < c)
    (h : 0 < ((c * hi : ℤ) : ℝ) * 1 + ((-D : ℤ) : ℝ) * ((c : ℝ) * x)) : (D : ℝ) * x ≤ hi := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have e : (c : ℝ) * (hi - D * x) = ((c * hi : ℤ) : ℝ) * 1 + ((-D : ℤ) : ℝ) * ((c : ℝ) * x) := by push_cast; ring
  have := pos_of_mul_pos_right (e ▸ h) hc'.le
  linarith

theorem rows : rowsOk (kMul Pf) gens tab 1 (tab.length - 1) = true := by
  rw [CubDodKZ.ntab]
  exact {chain(0)}

theorem kside : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∃ pst : Fin 3 → ℝ,
      (∀ k : Fin 3, ((nth CubDodNear.X.qlo k 0 : ℤ) : ℝ) ≤ (CubDodNear.X.D : ℝ) * pst k ∧
        (CubDodNear.X.D : ℝ) * pst k ≤ ((nth CubDodNear.X.qhi k 0 : ℤ) : ℝ)) ∧
      (((nth CubDodNear.X.qlo 3 0 : ℤ) : ℝ) ≤ (CubDodNear.X.D : ℝ) * ((2 + √5) / 2 * γ) ∧
        (CubDodNear.X.D : ℝ) * ((2 + √5) / 2 * γ) ≤ ((nth CubDodNear.X.qhi 3 0 : ℤ) : ℝ)) ∧
      (∀ k < CubDodNear.cands.length, nth CubDodNear.ez k false = true →
        pEval Pe.ps (F0P Pe (nth CubDodNear.cands k cd0)) pst -
          ((2 + √5) / 2 * γ) * pEval Pe.ps (GP Pe (nth CubDodNear.cands k cd0)) pst = 0) := by
  obtain ⟨γ, hγ, hf⟩ := root_exists_of_rootOk CubDodKZ.root
  refine ⟨γ, hγ, hf, ?_⟩
  set S := KS Pf γ hf CubDodKZ.monic with hS
  have hb : S.Brk sqb ((2 : ℝ) ^ {KB}) := brk_K CubDodKZ.sqb_len CubDodKZ.brk hγ
  have hK : (0 : ℝ) < 2 ^ {KB} := by positivity
  have hzK : ∀ {{x : FE}}, S.good x → upIsZero x = true → S.val x = 0 := fun {{x}} _ h => KS_zero x h
  have sgn : ∀ {{a : FE}}, S.good a → ksgn sqb a = some 1 → 0 < S.val a := by
    intro a ha h
    rcases ksgn_spec hb hK (fun a h => KS_zero a h) ha h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · norm_num at h
    · norm_num at h
  obtain ⟨hl5, hgl, hol, hxl, hsl⟩ := CubDodKZ.shape
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := by
    intro g hg
    simp only [List.all_eq_true, beq_iff_eq] at hgl
    have hm : nth gens g [] ∈ gens := by unfold nth; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
    exact hgl _ hm
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g := fun g h => ⟨good_g g h, rfl⟩
  have hone : S.good oneK := hol
  have hone1 : S.val oneK = 1 := by
    show upEval oneK γ = 1
    rw [CubDodKZ.one_eq]; simp [upEval_replicate_zero]
  have hxg : S.val xg = γ := by
    show upEval xg γ = γ
    rw [CubDodKZ.xg_eq]; simp [upEval_replicate_zero]
  have hxgg : S.good xg := hxl
  -- `r = k5 √5`
  have g4 := good_g 4 (by rw [hl5]; norm_num)
  have g3 := good_g 3 (by rw [hl5]; norm_num)
  have hr0 : 0 < a 4 := sgn g4 CubDodKZ.r5_pos
  have hk5 : (0 : ℝ) < k5 := by exact_mod_cast CubDodKZ.k5_pos
  have k5ne : k5 ≠ 0 := by have := CubDodKZ.k5_pos; omega
  have hsq : a 4 * a 4 = 5 * (k5 : ℝ) ^ 2 := by
    have h := hzK (S.good_add (S.good_mul g4 g4) (S.good_smul _ hone)) CubDodKZ.r5sq
    rw [S.val_add (S.good_mul g4 g4) (S.good_smul _ hone), S.val_mul g4 g4, S.val_smul, hone1] at h
    push_cast at h
    simp only [ha]; linear_combination h
  have ha4 : a 4 = k5 * √((5 : ℕ) : ℝ) := by
    have h5 : √((5 : ℕ) : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : 0 < a 4 + k5 * √((5 : ℕ) : ℝ) := by positivity
    have : (a 4 - k5 * √((5 : ℕ) : ℝ)) * (a 4 + k5 * √((5 : ℕ) : ℝ)) = 0 := by
      have e : (a 4 - k5 * √((5 : ℕ) : ℝ)) * (a 4 + k5 * √((5 : ℕ) : ℝ)) =
          a 4 * a 4 - (k5 : ℝ) ^ 2 * √((5 : ℕ) : ℝ) ^ 2 := by ring
      rw [e, hsq, h5]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have ha3 : 0 < a 3 := sgn g3 CubDodKZ.W_pos
  -- `s0n = 2 k5 · S₀`
  have s2ne : (2 * k5 : ℤ) ≠ 0 := by omega
  have hs0g : S.good s0n := hsl
  have hs0v : S.val s0n = ((2 * k5 : ℤ) : ℝ) * ((2 + √5) / 2 * γ) := by
    have e := CubDodKZ.s0n_eq
    have g1 := S.good_add (S.good_smul (2 * k5) hone) g4
    rw [e, show kMul Pf (fadd (fsmul (2 * k5) oneK) (nth gens 4 [])) xg =
      S.mul (fadd (fsmul (2 * k5) oneK) (nth gens 4 [])) xg from rfl, S.val_mul g1 hxgg,
      S.val_add (S.good_smul _ hone) g4, S.val_smul, hone1, hxg]
    have : S.val (nth gens 4 []) = a 4 := rfl
    rw [this, ha4]; push_cast; ring
  have hrows : rowsOk S.mul gens tab 1 (tab.length - 1) = true := rows
  refine ⟨fun i => a i.val / a 3, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨h1, h2⟩ := CubDodKZ.qbox k
    have gk := good_g k (by rw [hl5]; omega)
    have v1 := sgn (S.good_add (S.good_smul _ gk) (S.good_smul _ g3)) h1
    have v2 := sgn (S.good_add (S.good_smul _ g3) (S.good_smul _ gk)) h2
    rw [S.val_add (S.good_smul _ gk) (S.good_smul _ g3), S.val_smul, S.val_smul] at v1
    rw [S.val_add (S.good_smul _ g3) (S.good_smul _ gk), S.val_smul, S.val_smul] at v2
    have e : ∀ y : ℝ, y * (a k / a 3) = y * a k / a 3 := fun y => by ring
    simp only [e]
    constructor
    · rw [le_div_iff₀ ha3]; simp only [ha] at v1 ⊢; push_cast at v1 ⊢; linarith
    · rw [div_le_iff₀ ha3]; simp only [ha] at v2 ⊢; push_cast at v2 ⊢; linarith
  · obtain ⟨h1, h2⟩ := CubDodKZ.sbox
    have v1 := sgn (S.good_add (S.good_smul _ hs0g) (S.good_smul _ hone)) h1
    have v2 := sgn (S.good_add (S.good_smul _ hone) (S.good_smul _ hs0g)) h2
    rw [S.val_add (S.good_smul _ hs0g) (S.good_smul _ hone), S.val_smul, S.val_smul, hs0v, hone1] at v1
    rw [S.val_add (S.good_smul _ hone) (S.good_smul _ hs0g), S.val_smul, S.val_smul, hs0v, hone1] at v2
    have hc : (0 : ℤ) < 2 * k5 := by have := CubDodKZ.k5_pos; omega
    exact ⟨box_lo hc v1, box_hi hc v2⟩
  · intro k hk hez
    rw [CubDodKZ.ps_eq]
    have hk4 : k < 4 := by simpa [CubDodNear.cands] using hk
    interval_cases k
{cases}

end PackLean.A12.Test.CubDodK
''', encoding='utf8')
print('wrote CubDodK.lean')
