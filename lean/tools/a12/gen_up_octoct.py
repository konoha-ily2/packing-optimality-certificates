"""A14 (F9): exact upper bound for octinoct. With S₀ = √2/2·(γ/lK), build a feasible point (R*, t*) of the LP of Pe over L = K[√2].

A copy of gen_up_cubdod.py (K -> L, √5 -> √2, k5 -> 1). An element is an integer vector u ++ v of length 2d (value u(γ) + √2 v(γ)), and the product is lmul.
R* = rqList(W, U₀, U₁, U₂)/N (gens are [U₀, U₁, U₂, W, r] of OctOctKD, r = 0 ++ 1).
t* = T/(dt·N): solve for 3 active rows (value 0) with independent normals (inverse matrix over Q(√2)).
Rows of Lean (rowK in A12/UpL.lean, p = 2, k = 1, sc = lK):
  rowK j l = 2·dt·lK·Σ_{i,m}(w₀·rq_im + w₁·rrq_im) + 2·dv·lK·Σ_i(n₀·T_i + n₁·rT_i) − dn·dv·dt·NS
  (NS = N·s0n, the value of s0n is 2·lK·S₀), and the value is 2·dn·dv·dt·lK·N·(NC_j·(R*V_l) + NC_j·t* − S₀).
The splitting face is UpK.faceK (k = 1). The sign is UpL.lle0 (both halves are 0, or qsgn = −1).

Usage: python -X utf8 lean/tools/a12/gen_up_octoct.py [--write]
"""
import ast, re, sys
from fractions import Fraction as Fr
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TEST = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test'
KD = (TEST / 'OctOctKD.lean').read_text(encoding='utf8')
DATA = (ROOT / 'lean' / 'PackLean' / 'D44' / 'Octinoct' / 'Data.lean').read_text(encoding='utf8')
CH = 2  # chunks of 2 normals each


def kdef(name):
    m = re.search(r'^def ' + name + r' : [^:]*?:= (.*?)(?=^def |\Z)', KD, re.S | re.M)
    return m.group(1).strip()


def pdef(name):
    m = re.search(r'^\s*' + name + r' := (.*)$', DATA, re.M)
    return m.group(1).strip()


Pf = ast.literal_eval(kdef('Pf'))
d = len(Pf) - 1
lK = int(kdef('lK'))
gl, gh = int(kdef('gl')), int(kdef('gh'))
GENS = ast.literal_eval(kdef('gens'))
s0n = ast.literal_eval(kdef('s0n'))
D2 = ast.literal_eval(kdef('D2'))
sqb = ast.literal_eval(kdef('sqb').replace('(', '[').replace(')', ']'))
U0, U1, U2, W, RR = GENS
verts = ast.literal_eval(pdef('verts'))
normals = ast.literal_eval(pdef('normals'))
n0 = ast.literal_eval(pdef('n0'))
dv, dn, dn0 = int(pdef('dv')), int(pdef('dn')), int(pdef('dn0'))
md = re.search(r'd0 := ⟨(\[[^\]]*\]), (\d+)⟩', DATA)
d0num, d0den = ast.literal_eval(md.group(1)), int(md.group(2))
assert pdef('ps') == '[2]'
print('verts', len(verts), ' normals', len(normals), ' d', d)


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
def lmul(a, b):
    u1, v1, u2, v2 = a[:d], a[d:], b[:d], b[d:]
    return fadd(kMul(u1, u2), kMul(D2, kMul(v1, v2))) + fadd(kMul(u1, v2), kMul(u2, v1))
ZERO = [0] * (2 * d)
def lsum(xs):
    z = ZERO
    for x in xs: z = fadd(z, x)
    return z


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


def lsgn(x):  # qsgn (kMul Pf) (ksgn sqb) D2 (take d) (drop d)
    u, v = x[:d], x[d:]
    a, b = ksgn(u), ksgn(v)
    if a is None or b is None: return None
    if b == 0 or a == 0 or a == b: return comb(a, b, 0)
    c = ksgn(fadd(kMul(u, u), fsmul(-1, kMul(D2, kMul(v, v)))))
    return None if c is None else comb(a, b, c)


def lle0(x):
    return all(c == 0 for c in x) or lsgn(x) == -1


# ---- R*: rqList(w, x, y, z) (order of UpK.rqF)
def rqF(w, x, y, z):
    ww, xx, yy, zz = lmul(w, w), lmul(x, x), lmul(y, y), lmul(z, z)
    xy, wz, xz, wy, yz, wx = lmul(x, y), lmul(w, z), lmul(x, z), lmul(w, y), lmul(y, z), lmul(w, x)
    sub = lambda a, b: fadd(a, fsmul(-1, b))
    return [sub(sub(fadd(ww, xx), yy), zz), fsmul(2, sub(xy, wz)), fsmul(2, fadd(xz, wy)),
            fsmul(2, fadd(xy, wz)), sub(sub(fadd(ww, yy), xx), zz), fsmul(2, sub(yz, wx)),
            fsmul(2, sub(xz, wy)), fsmul(2, fadd(yz, wx)), sub(sub(fadd(ww, zz), xx), yy)]


RQ = rqF(W, U0, U1, U2)
RRQ = [lmul(RR, e) for e in RQ]
NK = fadd(lmul(W, W), fadd(lmul(U0, U0), fadd(lmul(U1, U1), lmul(U2, U2))))   # UpK.nF
NS = lmul(NK, s0n)
assert lsgn(NK) == 1


def vg(v, i): return v[i] if i < len(v) else [0, 0]


# ---- Numerical values (only to find the active rows)
import mpmath as mp
mp.mp.dps = 3000
DG = mp.mpf(2) ** 4000
g = mp.findroot(lambda t: sum(mp.mpf(c) * t ** i for i, c in enumerate(Pf)), (mp.mpf(gl) + 1) / DG)
assert mp.mpf(gl) / DG <= g <= mp.mpf(gh) / DG
s2r = mp.sqrt(2)
kv = lambda c: mp.fsum(mp.mpf(x) * g ** i for i, x in enumerate(c[:d])) + s2r * mp.fsum(mp.mpf(x) * g ** i for i, x in enumerate(c[d:]))
q2 = lambda e: mp.mpf(e[0]) + s2r * e[1]
Nv = kv(NK)
Rv = [kv(e) / Nv for e in RQ]
S0 = s2r / 2 * g / lK
assert abs(kv(s0n) - 2 * lK * S0) < mp.mpf(10) ** -2000 * abs(kv(s0n))
NCv = [[q2(vg(n, i)) / dn for i in range(3)] for n in normals]
Vv = [[q2(vg(v, i)) / dv for i in range(3)] for v in verts]
RV = [[mp.fsum(Rv[3 * i + m] * V[m] for m in range(3)) for i in range(3)] for V in Vv]
base = {(j, l): mp.fsum(NC[i] * RV[l][i] for i in range(3)) - S0 for j, NC in enumerate(NCv) for l in range(len(Vv))}


# Rational arithmetic over Q(√2) ((a, b) = a + b√2, Fraction)
def qm(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def qa(x, y): return (x[0] + y[0], x[1] + y[1])
def qs(x, y): return (x[0] - y[0], x[1] - y[1])
def qinv(x):
    nrm = x[0] * x[0] - 2 * x[1] * x[1]
    return (Fr(x[0]) / nrm, Fr(-x[1]) / nrm)


def det3(M):
    t = (0, 0)
    for (a, b, c, s) in [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (1, 0, 2, -1), (2, 1, 0, -1)]:
        p = qm(qm(M[0][a], M[1][b]), M[2][c])
        t = qa(t, (s * p[0], s * p[1]))
    return t


# Numerical LP: min z, base(j,l) + NC_j·t ≤ z, (R n0)·t ≤ −D0 (in float, only to find the active rows)
import numpy as np
from scipy.optimize import linprog
hj = [max(base[(j, l)] for l in range(len(Vv))) for j in range(len(NCv))]
n0v = [q2(vg(n0, m)) / dn0 for m in range(3)]
Rn0 = [float(mp.fsum(Rv[3 * i + m] * n0v[m] for m in range(3))) for i in range(3)]
D0 = (d0num[0] + 2 ** 0.5 * d0num[1]) / d0den
Aub = [[float(NCv[j][i]) for i in range(3)] + [-1.0] for j in range(len(NCv))] + [Rn0 + [0.0]]
bub = [-float(h) for h in hj] + [-D0]
lp = linprog([0, 0, 0, 1], A_ub=Aub, b_ub=bub, bounds=[(None, None)] * 4, method='highs')
tz = lp.x
print('z of the LP (should be 0)', tz[3], ' t', tz[:3], ' remainder of the face', float(np.dot(Rn0, tz[:3]) + D0))
tnum = [mp.mpf(x) for x in tz[:3]]
val = {k: v + mp.fsum(NCv[k[0]][i] * tnum[i] for i in range(3)) for k, v in base.items()}
act = sorted([k for k, v in val.items() if abs(v) < 1e-9], key=lambda k: k)
print('rows with value 0', len(act), act)
choice = None
for a in range(len(act)):
    for b in range(a + 1, len(act)):
        for c in range(b + 1, len(act)):
            rows3 = [act[a], act[b], act[c]]
            M = [[tuple(Fr(x) for x in vg(normals[j], i)) for i in range(3)] for j, _ in rows3]
            if det3(M) != (0, 0):
                choice = rows3; break
        if choice: break
    if choice: break
assert choice, 'there are no 3 independent rows'
print('3 rows to solve', choice)
M = [[tuple(Fr(x) for x in vg(normals[j], i)) for i in range(3)] for j, _ in choice]  # dn·NC
Dinv = qinv(det3(M))


def cof(M, i, j):
    r = [x for x in range(3) if x != i]; c = [y for y in range(3) if y != j]
    p = qs(qm(M[r[0]][c[0]], M[r[1]][c[1]]), qm(M[r[0]][c[1]], M[r[1]][c[0]]))
    s = 1 if (i + j) % 2 == 0 else -1
    return (s * p[0], s * p[1])


Minv = [[qm(cof(M, k, i), Dinv) for k in range(3)] for i in range(3)]


# Multiply an element of L by an element of Q(√2): (a + b√2)·x = a·x + b·(r·x) (r has value √2)
def kq(q, x, rx):
    return [Fr(q[0]) * xi + Fr(q[1]) * rxi for xi, rxi in zip(x, rx)]


def lhsK(j, l):
    z = [Fr(0)] * (2 * d)
    for i in range(3):
        for m in range(3):
            w = qm(vg(normals[j], i), vg(verts[l], m))
            z = [a + b for a, b in zip(z, kq(w, RQ[3 * i + m], RRQ[3 * i + m]))]
    return z


NS0 = [Fr(x, 2 * lK) for x in NS]   # N·S₀
bK = []
for (j, l) in choice:
    Lh = lhsK(j, l)
    bK.append([dn * a - b / dv for a, b in zip(NS0, Lh)])  # N·(dn·S₀ − dn·NC_j·R V_l)


def lmulF(a, b):
    den = lcm(*[x.denominator for x in a]) if a else 1
    ai = [int(x * den) for x in a]
    return [Fr(x, den) for x in lmul(ai, b)]


rbK = [lmulF(b, RR) for b in bK]
Tp = []
for i in range(3):
    z = [Fr(0)] * (2 * d)
    for k in range(3):
        z = [a + b for a, b in zip(z, kq(Minv[i][k], bK[k], rbK[k]))]
    Tp.append(z)
dt = lcm(*[x.denominator for z in Tp for x in z])
T = [[int(x * dt) for x in z] for z in Tp]
RT = [lmul(RR, t) for t in T]
print('digits of dt', len(str(dt)), ' max digits of T', max(len(str(abs(x))) for t in T for x in t))


# ---- rowK of Lean (UpL, p = 2, k = 1, sc = lK)
def rowK(j, l):
    A = ZERO
    for i in range(3):
        for m in range(3):
            w = qm(vg(normals[j], i), vg(verts[l], m))
            A = fadd(A, fadd(fsmul(w[0], RQ[3 * i + m]), fsmul(w[1], RRQ[3 * i + m])))
    Bq = ZERO
    for i in range(3):
        n = vg(normals[j], i)
        Bq = fadd(Bq, fadd(fsmul(n[0], T[i]), fsmul(n[1], RT[i])))
    return fadd(fadd(fsmul(2 * dt * lK, A), fsmul(2 * dv * lK, Bq)), fsmul(-(dn * dv * dt), NS))


sg = {}
for j in range(len(normals)):
    for l in range(len(verts)):
        r = rowK(j, l)
        sg[(j, l)] = 0 if all(c == 0 for c in r) else lsgn(r)
cnt = {s: sum(1 for v in sg.values() if v == s) for s in (0, -1, 1, None)}
print('signs of rows', cnt)
assert cnt[1] == 0 and cnt[None] == 0, [k for k, v in sg.items() if v not in (0, -1)]

# ---- Splitting face
RnK = []
for i in range(3):
    z = ZERO
    for m in range(3):
        e = vg(n0, m)
        z = fadd(z, fadd(fsmul(e[0], RQ[3 * i + m]), fsmul(e[1], RRQ[3 * i + m])))
    RnK.append(z)
FT = fadd(lmul(RnK[0], T[0]), fadd(lmul(RnK[1], T[1]), lmul(RnK[2], T[2])))   # UpK.sum3
NN = lmul(NK, NK)
RNN = lmul(RR, NN)
faceK = fadd(fsmul(d0den, FT), fsmul(dn0 * dt, fadd(fsmul(d0num[0], NN), fsmul(d0num[1], RNN))))
fz = all(c == 0 for c in faceK)
print('splitting face: is 0', fz, ' sign', None if fz else lsgn(faceK), ' estimate of the value', mp.nstr(kv(faceK) / (dn0 * dt * Nv ** 2 * d0den), 10))
assert lle0(faceK)

if '--write' not in sys.argv:
    sys.exit(0)

# ---- Output
L = lambda a: '[' + ', '.join(str(x) for x in a) + ']'
LL = lambda xs: '[\n  ' + ',\n  '.join(L(x) for x in xs) + ']'
hdr = '-- Generated by lean/tools/a12/gen_up_octoct.py (A14). Do not edit.\n'
(TEST / 'OctOctUpD.lean').write_text(hdr + f'''import PackLean.A12.Test.OctOctKD

/-! # A14: the data of the feasible point of octinoct in `L = K[√2]`

`rq = rqList(W, U₀, U₁, U₂)` (entries of `N R*`), `rrq = r·rq`, `NK = N = W² + U₀² + U₁² + U₂²`, `NS = N·s0n`,
`T` (`t* = T/(dt·N)`), `rT = r·T`, `NN = N²`, `rNN = r·N²`, `FT = Σ_i (R* n0 scaled)_i·T_i`.  Checked in `OctOctUpZ`. -/

namespace PackLean.A12.Test.OctOctUpD

def dt : Int := {dt}
def rq : List (List Int) := {LL(RQ)}
def rrq : List (List Int) := {LL(RRQ)}
def NK : List Int := {L(NK)}
def NS : List Int := {L(NS)}
def T : List (List Int) := {LL(T)}
def rT : List (List Int) := {LL(RT)}
def NN : List Int := {L(NN)}
def rNN : List Int := {L(RNN)}
def FT : List Int := {L(FT)}

end PackLean.A12.Test.OctOctUpD
''', encoding='utf8')

opens = '''open PackLean.A12 PackLean.A12.UpK PackLean.A12.Test.OctOctKD PackLean.A12.Test.OctOctUpD
open PackLean.D28 (fadd fsmul nth)
open PackLean.P1k.OctOctEq.PEq (Pe)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
imps = '''import PackLean.A12.Test.OctOctUpD
import PackLean.A12.UpL
import PackLean.P1k.OctOctEq.PEq
'''
(TEST / 'OctOctUpZ.lean').write_text(hdr + imps + f'''
/-! A14: the data of `OctOctUpD` is what it says (each one `decide +kernel` on `lmul`), and the face row is `≤ 0`. -/

namespace PackLean.A12.Test.OctOctUpZ
{opens}
theorem lens : rq.length = 9 ∧ rrq.length = 9 ∧ T.length = 3 ∧ rT.length = 3 ∧
    ((rq ++ rrq ++ T ++ rT ++ [NK, NS, NN, rNN, FT]).all fun e => e.length == 2 * (Pf.length - 1)) = true := by
  decide +kernel
theorem rq_eq : rq = rqF (lmul Pf D2) (nth gens 3 []) (nth gens 0 []) (nth gens 1 []) (nth gens 2 []) := by
  decide +kernel
theorem rrq_eq : rrq = rq.map (lmul Pf D2 (nth gens 4 [])) := by decide +kernel
theorem NK_eq : NK = nF (lmul Pf D2) (nth gens 3 []) (nth gens 0 []) (nth gens 1 []) (nth gens 2 []) := by
  decide +kernel
theorem NS_eq : NS = lmul Pf D2 NK s0n := by decide +kernel
theorem rT_eq : rT = T.map (lmul Pf D2 (nth gens 4 [])) := by decide +kernel
theorem NN_eq : NN = lmul Pf D2 NK NK := by decide +kernel
theorem rNN_eq : rNN = lmul Pf D2 (nth gens 4 []) NN := by decide +kernel
theorem FT_eq : FT = ftF (lmul Pf D2) 1 Pe.nb rq rrq Pe.n0 T := by decide +kernel
theorem face : UpL.lle0 Pf sqb D2 (faceK 1 dt Pe.dn0 Pe.d0.den Pe.d0.num FT NN rNN) = true := by decide +kernel
theorem dims : Pe.ps = [2] ∧ 0 < Pe.dn ∧ 0 < Pe.dv ∧ 0 < Pe.dn0 ∧ 0 < Pe.d0.den ∧ (0 : ℤ) < dt ∧
    Pe.normals.length = {len(normals)} := by decide +kernel

end PackLean.A12.Test.OctOctUpZ
''', encoding='utf8')
RD = TEST / 'OctOctUpR'
RD.mkdir(exist_ok=True)
for old in RD.glob('R*.lean'): old.unlink()
chunks = []
j0 = 0
while j0 < len(normals):
    c = min(CH, len(normals) - j0)
    nm = f'R{len(chunks):02d}'
    chunks.append((nm, j0, c))
    (RD / f'{nm}.lean').write_text(hdr + imps + f'''
/-! A14: the rows of the normals {j0}–{j0 + c - 1} (all vertices) are `≤ 0`. -/

namespace PackLean.A12.Test.OctOctUpR.{nm}
{opens}
theorem ok : UpL.rowsLe (UpL.lle0 Pf sqb D2) 2 1 dt lK Pe.dv Pe.dn Pe.nb rq rrq T rT NS Pe.normals Pe.verts {j0} {c} = true := by
  decide +kernel

end PackLean.A12.Test.OctOctUpR.{nm}
''', encoding='utf8')
    j0 += c


def chain(i):   # rows 0 … (up to the end of chunks[i])
    nm, j0, c = chunks[i]
    if i == 0:
        return f'OctOctUpR.{nm}.ok'
    return f'(UpL.rowsLe_add 0 {j0} {c} {chain(i - 1)} OctOctUpR.{nm}.ok)'


(TEST / 'OctOctUpRows.lean').write_text(hdr + '\n'.join(f'import PackLean.A12.Test.OctOctUpR.{c[0]}' for c in chunks) + f'''

/-! A14: all the rows of the feasible point of octinoct are `≤ 0` (the segments `OctOctUpR.R*` joined). -/

namespace PackLean.A12.Test.OctOctUpRows
open PackLean.A12 PackLean.A12.Test PackLean.A12.Test.OctOctKD PackLean.A12.Test.OctOctUpD
open PackLean.P1k.OctOctEq.PEq (Pe)

theorem rows : UpL.rowsLe (UpL.lle0 Pf sqb D2) 2 1 dt lK Pe.dv Pe.dn Pe.nb rq rrq T rT NS Pe.normals Pe.verts
    0 {len(normals)} = true :=
  {chain(len(chunks) - 1)}

end PackLean.A12.Test.OctOctUpRows
''', encoding='utf8')
KDM = 'PackLean.A12.Test.OctOctUpD'
items = ['PackLean.A12.UpL', KDM, f'PackLean.A12.UpL,{KDM}:PackLean.A12.Test.OctOctUpZ'] + \
    [f'PackLean.A12.UpL,{KDM}:PackLean.A12.Test.OctOctUpR.{c[0]}' for c in chunks]
(ROOT / 'lean' / 'tools' / 'a12' / 'up_octoct_items.txt').write_text('\n'.join(items) + '\n', encoding='utf8')
print('wrote: OctOctUpD, UpZ, UpR', len(chunks), 'files, UpRows; targets', len(items), 'files')
