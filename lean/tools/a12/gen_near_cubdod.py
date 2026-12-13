"""A12 stage 3: write the near region of cubindod (24 boxes of equality, the first-order form of Lemma Q) in the form of A12.NearX.nearRunX.

The center p* and S₀ = C₀ s₀ are elements of K. In a Lean leaf they are treated as "variables of a very narrow box" (q, s) (design section 16).
Here we write the constants of the boxes (the boxes of q and s on the scale D = 2^200, and ρ₁·D), Cand for the 4 candidates (5, 6, 11, 13 of P1k),
and the trees and weights for 6 faces x 4 quadrants. The candidate indices follow the order of d44_problems (the same as the near-region JSON of f6).
The values of p* and S₀ are computed only with mpmath (500 digits). That they lie in the boxes is shown separately on the K side in Lean.

Weights: Φ'_k of P1k = |det M_k| · c · (F_k of Lean) (c is a positive number independent of the candidate), so
the Lean weight is proportional to w_Py · |det M_k|. We round to integers (multiplied by 2^40).

Usage: python -X utf8 lean/tools/a12/gen_near_cubdod.py
Output: lean/PackLean/A12/Test/CubDodNear.lean, the 24 leaves of stage 4 (Test/CubDodNearL/) and CubDodNearAll.lean
"""
import json, math, os, sys
from fractions import Fraction as Fr
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parents[3]
GO = ROOT / 'pp' / 'global_opt'
sys.path.insert(0, str(GO))
os.chdir(GO)
import d16e_common as C  # noqa: E402

_orig_init = C.Problem.__init__


def _init(self, *args, **kw):
    _orig_init(self, *args, **kw)
    self.CVERTS = list(args[9]) if len(args) > 9 else list(kw['cverts'])


C.Problem.__init__ = _init
import d44_problems as DP  # noqa: E402
DP.install()
QD = C.QD
P = DP.build('cubindod')

mp.mp.dps = 500

# ---- Candidates (number in P1k -> J, α; in the order of d44)
CANDS = {5: ([0, 2, 3], [0, 4, 2]), 6: ([0, 2, 3], [0, 6, 2]), 11: ([0, 3, 5], [0, 2, 6]), 13: ([0, 5, 7], [0, 6, 2])}
ORDER = [5, 6, 11, 13]


def comps(x):
    return list(QD.c(x).v)


def qden(x):
    return math.lcm(*[c.denominator for c in comps(x)])


def fe(x, d):
    vs = [c * d for c in comps(x)]
    assert all(v.denominator == 1 for v in vs)
    return '[' + ', '.join(str(int(v)) for v in vs) + ']'


Ms, dets = [], {}
for k in ORDER:
    J = CANDS[k][0]
    M = [[P.NORMALS[J[cc]][r] for cc in range(3)] for r in range(3)]
    dM = C.det3(M)
    assert dM != 0
    Ms.append(C.inv3(M))
    dets[k] = abs(float(QD.c(dM)))
dm = math.lcm(*[qden(x) for M in Ms for row in M for x in row])
cand_s = []
for k, Mi in zip(ORDER, Ms):
    J, al = CANDS[k]
    m = '[' + ', '.join('[' + ', '.join(fe(x, dm) for x in row) + ']' for row in Mi) + ']'
    cand_s.append(f'{{ J := {J}, al := {al}, minv := {m}, dm := {dm} }}')

# ---- p* and S₀ (numerical, 500 digits)
fld = json.load(open(GO / 'f6' / 'f6_cubindod_field.json', encoding='utf8'))
Pm = [int(c) for c in json.load(open(GO / 'f6' / 'f6_cubindod_minpoly.json', encoding='utf8'))['coeffs_low_to_high']]
f = lambda t: sum(mp.mpf(c) * t ** i for i, c in enumerate(Pm))
s0 = mp.findroot(f, mp.mpf('0.91554385317939944916'))
assert mp.mpf('0.9155') < s0 < mp.mpf('0.9156')


def el(name):
    e = fld['elems'][name]
    return sum(mp.mpf(int(c)) * s0 ** i for i, c in enumerate(e['num_low_to_high'])) / mp.mpf(int(e['den']))


qs = [mp.mpf(1), el('a'), el('b'), el('c')]
QH = [int(c) for c in json.load(open(GO / 'd44_rhat.json', encoding='utf8'))['cubindod']['q_num']]
qh = [mp.mpf(c) for c in QH]


def qmul(p, q):
    w1, x1, y1, z1 = p
    w2, x2, y2, z2 = q
    return [w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2, w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
            w1 * y2 + y1 * w2 + z1 * x2 - x1 * z2, w1 * z2 + z1 * w2 + x1 * y2 - y1 * x2]


WU = qmul(qs, [qh[0], -qh[1], -qh[2], -qh[3]])
pst = [WU[i] / WU[0] for i in (1, 2, 3)]
phi = (1 + mp.sqrt(5)) / 2
S0 = phi ** 3 / 2 * s0
print('p* ≈', [mp.nstr(x, 6) for x in pst], ' S0 ≈', mp.nstr(S0, 30))
assert all(abs(x) < mp.mpf(2) ** -60 for x in pst)

DEXP = 128
D = 2 ** DEXP


def ibox(x):
    c = int(mp.nint(x * D))
    return c - 2, c + 2      # width 4 (even); the true value is within 2^-128 of the center (far larger than the numerical error 10^-400)


def sbox(x):
    # q is a symmetric box centered at 0 (lb7 does not expand binomially; p* is about 10^-22, so the width is small enough)
    m = int(mp.ceil(abs(x) * D)) + 2
    return -m, m


qlo, qhi = zip(*([sbox(x) for x in pst] + [ibox(S0)]))
RHO1 = Fr(1, 4096) + Fr(1, 2 ** 60)
r1 = RHO1 * D
assert r1.denominator == 1 and r1.numerator % 2 == 0
r1 = int(r1)

# ---- Trees and weights (the 24 boxes of the near-region JSON of f6, weights accepted by the P1k check)
W_PY = {  # weights of "own check" in cubindod_check.out.txt (candidate numbers of P1k)
    ('x=+1', 0, 0): {11: Fr(1)}, ('x=+1', 0, 1): {6: Fr(1)}, ('x=+1', 1, 0): {11: Fr(1)}, ('x=+1', 1, 1): {11: Fr(1)},
    ('x=-1', 0, 0): {5: Fr(371949023627, 1099511627776), 13: Fr(727562604149, 1099511627776)},
    ('x=-1', 0, 1): {5: Fr(367539518769, 1099511627776), 6: Fr(55423481495, 549755813888), 13: Fr(19410160813, 34359738368)},
    ('x=-1', 1, 0): {5: Fr(1)}, ('x=-1', 1, 1): {5: Fr(1)},
    ('y=+1', 0, 0): {5: Fr(1)}, ('y=+1', 0, 1): {5: Fr(1)}, ('y=+1', 1, 0): {5: Fr(1)}, ('y=+1', 1, 1): {5: Fr(1)},
    ('y=-1', 0, 0): {13: Fr(1)}, ('y=-1', 0, 1): {6: Fr(1)}, ('y=-1', 1, 0): {11: Fr(1)}, ('y=-1', 1, 1): {6: Fr(1)},
    ('z=+1', 0, 0): {6: Fr(1)}, ('z=+1', 0, 1): {5: Fr(1)}, ('z=+1', 1, 0): {6: Fr(1)}, ('z=+1', 1, 1): {6: Fr(1)},
    ('z=-1', 0, 0): {13: Fr(1)}, ('z=-1', 0, 1): {5: Fr(371949023627, 1099511627776), 13: Fr(727562604149, 1099511627776)},
    ('z=-1', 1, 0): {13: Fr(1)},
    ('z=-1', 1, 1): {5: Fr(333448865389, 1099511627776), 11: Fr(267717424213, 1099511627776), 13: Fr(249172669087, 549755813888)},
}
dmin = min(dets.values())


def ws_lean(wd):
    if len(wd) == 1:
        return [(ORDER.index(next(iter(wd))), 1)]
    out = []
    for k, w in wd.items():
        v = int(round(float(w) * dets[k] / dmin * 2 ** 40))
        assert v > 0
        out.append((ORDER.index(k), v))
    return out


def leaf(face, a, b):
    return '.leaf ' + '[' + ', '.join(f'({i}, {w})' for i, w in ws_lean(W_PY[(face, a, b)])) + ']'


FACES = ['x=+1', 'x=-1', 'y=+1', 'y=-1', 'z=+1', 'z=-1']
faces = []
for fn in FACES:
    # root [0,−D,−D] to [r1,D,D]: lsplit halves a₁, then halves a₂ (lower half first)
    faces.append('[.split, .split, %s, %s, .split, %s, %s]' % (leaf(fn, 0, 0), leaf(fn, 0, 1), leaf(fn, 1, 0), leaf(fn, 1, 1)))

out = f'''-- Generated by lean/tools/a12/gen_near_cubdod.py (A12 stage 3). Do not edit.
import PackLean.A12.NearQxRun
import PackLean.P1k.CubDodEq.PEq

/-! # A12 stage 3: the near region of cubindod (the 24 boxes of the equality, first-order form)

Candidates 5, 6, 11, 13 of P1k (all with `Φ_k(p*) = 0`, proved in `K` apart), the `(q, s)` box of
`(p*, S₀)` with `D = 2^{DEXP}` (`q` in a box centred at `0`, `s` in a box of width `4/D`), `ρ₁ = 1/4096 + 2^-60`. -/

namespace PackLean.A12.Test.CubDodNear
open PackLean.D16 PackLean.A12.NearX
open PackLean.P1k.CubDodEq.PEq (Pe)

set_option maxRecDepth 100000

def X : NearC := {{ D := {D}, qlo := {list(qlo)}, qhi := {list(qhi)}, r1 := {r1}, dmax := 8 }}

def cands : List Cand := [
  {(',' + chr(10) + '  ').join(cand_s)}]

def ez : List Bool := [true, true, true, true]

def faces : List (List XTok) := [
  {(',' + chr(10) + '  ').join(faces)}]

end PackLean.A12.Test.CubDodNear
'''
dst = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test' / 'CubDodNear.lean'
dst.write_text(out, encoding='utf8')
print('wrote:', dst, ' ratio of |det|', {k: round(v / dmin, 6) for k, v in dets.items()})


# ---- Stage 4: one file per leaf (one lake build each) and the theorem that combines the 24
LD = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test' / 'CubDodNearL'
LD.mkdir(exist_ok=True)
FACE_IS = [(0, '1'), (0, '(-1)'), (1, '1'), (1, '(-1)'), (2, '1'), (2, '(-1)')]
names = []
for fi, fn in enumerate(FACES):
    i, sg = FACE_IS[fi]
    for a in (0, 1):
        for b in (0, 1):
            nm = f'F{fi}Q{a}{b}'
            names.append(nm)
            ws = '[' + ', '.join(f'({k}, {w})' for k, w in ws_lean(W_PY[(fn, a, b)])) + ']'
            (LD / f'{nm}.lean').write_text(f"""-- Generated by lean/tools/a12/gen_near_cubdod.py (A12 stage 4). Do not edit.
import PackLean.A12.Test.CubDodNear

/-! A12 stage 4: one leaf of the cubindod near region (face {fn}, quarter ({a}, {b})). -/

namespace PackLean.A12.Test.CubDodNearL.{nm}
open PackLean.D16 PackLean.A12.NearX PackLean.A12.Test.CubDodNear
open PackLean.P1k.CubDodEq.PEq (Pe)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem leaf : leafOkX Pe X ez (cfX Pe cands {i} {sg}) (quadX X {a} {b}) {ws} = true := by
  decide +kernel

end PackLean.A12.Test.CubDodNearL.{nm}
""", encoding='utf8')
imps = '\n'.join(f'import PackLean.A12.Test.CubDodNearL.{nm}' for nm in names)
fth = []
for fi in range(6):
    ls = ' '.join(f'CubDodNearL.F{fi}Q{a}{b}.leaf' for a in (0, 1) for b in (0, 1))
    fth.append(f'  have f{fi} := faceOkX_four (P := Pe) (cands := cands) (ez := ez) hq {ls}')
(LD.parent / 'CubDodNearAll.lean').write_text(f"""-- Generated by lean/tools/a12/gen_near_cubdod.py (A12 stage 4). Do not edit.
{imps}

/-! A12 stage 4: the cubindod near region from its 24 leaves (each checked in a file of its own). -/

namespace PackLean.A12.Test.CubDodNearAll
open PackLean.D16 PackLean.A12.NearX PackLean.A12.Test PackLean.A12.Test.CubDodNear
open PackLean.P1k.CubDodEq.PEq (Pe)

set_option maxRecDepth 100000

theorem head : nearHeadX Pe X cands = true := by decide +kernel

theorem quads : quadsOkX X = true := by decide +kernel

theorem near_run : nearRunX Pe X cands ez faces = true := by
  have hq := quads
{chr(10).join(fth)}
  exact nearRunX_of head f0 f1 f2 f3 f4 f5

end PackLean.A12.Test.CubDodNearAll
""", encoding='utf8')
print('leaf files', len(names), 'and CubDodNearAll.lean written')
