"""A13 stage 2 (F9): exact upper bound for cubindod. With S₀ = (2+√5)/2·γ, build a feasible point (R*, t*) of the LP of Pe over K = ℤ[γ]/(f).

R* = rqList(W, U₀, U₁, U₂)/N (N = W² + U₀² + U₁² + U₂², gens are [U₀, U₁, U₂, W, r] of CubDodKD).
t* = T/(dt·N): T is 3 integer elements of K. We build it by solving for 3 active rows (value 0) whose normals are independent (inverse matrix over Q(√5)).
The row elements of Lean (rowK of CubDodUp):
  rowK j l = 2k5·dt·Σ_{i,m}(k5·w₀·rq_im + w₁·rrq_im) + 2k5·dv·Σ_i(k5·n₀·T_i + n₁·rT_i) − dn·dv·dt·k5·NS
  (w = n_ji·v_lm ∈ ℤ[√5], rrq = r·rq, rT = r·T, NS = N·s0n), and the value is 2k5²·dn·dv·dt·N·(NC_j·(R*V_l) + NC_j·t* − S₀).
The splitting face: faceK = d0den·FT + dn0·dt·(k5·a·NN + b·rNN) (FT = Σ_i RnK_i·T_i, RnK_i = Σ_m(k5·n0m₀·rq_im + n0m₁·rrq_im),
  d0.num = [a, b]), and the value is k5·dn0·dt·N²·d0den·((R*n0)·t* + D0).
Here we replay Lean's kMul and ksgn and check that all rows are ≤ 0 (decided as 0 or negative) before writing.

Usage: python -X utf8 lean/tools/a12/gen_up_cubdod.py [--write]
"""
import ast, re, sys
from fractions import Fraction as Fr
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TEST = ROOT / 'lean' / 'PackLean' / 'A12' / 'Test'
KD = (TEST / 'CubDodKD.lean').read_text(encoding='utf8')
DATA = (ROOT / 'lean' / 'PackLean' / 'D44' / 'Cubindod' / 'Data.lean').read_text(encoding='utf8')


def kdef(name):
    m = re.search(r'^def ' + name + r' : [^:]*?:= (.*?)(?=^def |\Z)', KD, re.S | re.M)
    return m.group(1).strip()


def pdef(name):
    m = re.search(r'^\s*' + name + r' := (.*)$', DATA, re.M)
    return m.group(1).strip()


Pf = ast.literal_eval(kdef('Pf'))
d = len(Pf) - 1
k5 = int(kdef('k5'))
gl, gh = int(kdef('gl')), int(kdef('gh'))
GENS = ast.literal_eval(kdef('gens'))
s0n = ast.literal_eval(kdef('s0n'))
sqb = ast.literal_eval(kdef('sqb').replace('(', '[').replace(')', ']'))
U0, U1, U2, W, R5 = GENS
verts = ast.literal_eval(pdef('verts'))
normals = ast.literal_eval(pdef('normals'))
n0 = ast.literal_eval(pdef('n0'))
dv, dn, dn0 = int(pdef('dv')), int(pdef('dn')), int(pdef('dn0'))
md = re.search(r'd0 := ⟨(\[[^\]]*\]), (\d+)⟩', DATA)
d0num, d0den = ast.literal_eval(md.group(1)), int(md.group(2))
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
ZERO = [0] * d
def ksum(xs):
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


# ---- R*: rqList(w, x, y, z) (order of QuadSem.rqList)
def rqF(w, x, y, z):
    ww, xx, yy, zz = kMul(w, w), kMul(x, x), kMul(y, y), kMul(z, z)
    xy, wz, xz, wy, yz, wx = kMul(x, y), kMul(w, z), kMul(x, z), kMul(w, y), kMul(y, z), kMul(w, x)
    sub = lambda a, b: fadd(a, fsmul(-1, b))
    return [sub(sub(fadd(ww, xx), yy), zz), fsmul(2, sub(xy, wz)), fsmul(2, fadd(xz, wy)),
            fsmul(2, fadd(xy, wz)), sub(sub(fadd(ww, yy), xx), zz), fsmul(2, sub(yz, wx)),
            fsmul(2, sub(xz, wy)), fsmul(2, fadd(yz, wx)), sub(sub(fadd(ww, zz), xx), yy)]


RQ = rqF(W, U0, U1, U2)
RRQ = [kMul(R5, e) for e in RQ]
NK = ksum([kMul(W, W), kMul(U0, U0), kMul(U1, U1), kMul(U2, U2)])
NS = kMul(NK, s0n)
assert ksgn(NK) == 1


def vg(v, i): return v[i] if i < len(v) else [0, 0]


# ---- Numerical values (only to find the active rows)
import mpmath as mp
mp.mp.dps = 3000
DG = mp.mpf(2) ** 4000
g = mp.findroot(lambda t: sum(mp.mpf(c) * t ** i for i, c in enumerate(Pf)), (mp.mpf(gl) + 1) / DG)
assert mp.mpf(gl) / DG <= g <= mp.mpf(gh) / DG
kv = lambda c: mp.fsum(mp.mpf(x) * g ** i for i, x in enumerate(c))
s5 = mp.sqrt(5)
q5 = lambda e: mp.mpf(e[0]) + s5 * e[1]
Nv = kv(NK)
Rv = [kv(e) / Nv for e in RQ]
S0 = (2 + s5) / 2 * g
assert abs(kv(s0n) - 2 * k5 * S0) < mp.mpf(10) ** -2000 * abs(kv(s0n))
NCv = [[q5(vg(n, i)) / dn for i in range(3)] for n in normals]
Vv = [[q5(vg(v, i)) / dv for i in range(3)] for v in verts]
RV = [[mp.fsum(Rv[3 * i + m] * V[m] for m in range(3)) for i in range(3)] for V in Vv]
base = {(j, l): mp.fsum(NC[i] * RV[l][i] for i in range(3)) - S0 for j, NC in enumerate(NCv) for l in range(len(Vv))}

# ---- Active rows and t: the numerical t from the least squares of (NC_j)·t = −base over the active rows, then choose 3 independent rows from them
srt = sorted(base.items(), key=lambda kv_: -kv_[1])
print('top of base', [(k, mp.nstr(v, 8)) for k, v in srt[:16]])


# Rational arithmetic over Q(√5) ((a, b) = a + b√5, Fraction)
def qm(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def qa(x, y): return (x[0] + y[0], x[1] + y[1])
def qs(x, y): return (x[0] - y[0], x[1] - y[1])
def qinv(x):
    nrm = x[0] * x[0] - 5 * x[1] * x[1]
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
n0v = [q5(vg(n0, m)) / dn0 for m in range(3)]
Rn0 = [float(mp.fsum(Rv[3 * i + m] * n0v[m] for m in range(3))) for i in range(3)]
D0 = (d0num[0] + 5 ** 0.5 * d0num[1]) / d0den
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
D = det3(M)
Dinv = qinv(D)


def cof(M, i, j):
    r = [x for x in range(3) if x != i]; c = [y for y in range(3) if y != j]
    p = qs(qm(M[r[0]][c[0]], M[r[1]][c[1]]), qm(M[r[0]][c[1]], M[r[1]][c[0]]))
    s = 1 if (i + j) % 2 == 0 else -1
    return (s * p[0], s * p[1])


Minv = [[qm(cof(M, k, i), Dinv) for k in range(3)] for i in range(3)]  # (i, k) of (dn·NC)⁻¹ = adj/det


# Multiply an element of K by an element of Q(√5): (a + b√5)·x = a·x + (b/k5)·(r·x) (r has value k5√5)
def kq(q, x, rx):
    return [Fr(q[0]) * xi + Fr(q[1], k5) * rxi for xi, rxi in zip(x, rx)]


# N·(dn·dv·NC_j·R V_l) of row (j, l) as an element of K (Fraction coefficients): Σ_{i,m} w·rq_im, w = n_ji·v_lm
def lhsK(j, l):
    z = [Fr(0)] * d
    for i in range(3):
        for m in range(3):
            w = qm(vg(normals[j], i), vg(verts[l], m))
            z = [a + b for a, b in zip(z, kq(w, RQ[3 * i + m], RRQ[3 * i + m]))]
    return z


# (dn·NC_k)·t·N = b_k := the expression for dn times (N·S₀·dn − N·dn·NC_k·R V_l) (÷ dv): N·dn·NC·RV = lhsK/dv
NS0 = [Fr(x, 2 * k5) for x in NS]   # N·S₀
bK = []
for (j, l) in choice:
    L = lhsK(j, l)
    bK.append([dn * a - b / dv for a, b in zip(NS0, L)])  # N·(dn·S₀ − dn·NC_j·R V_l)
rB = [[Fr(0)] * d for _ in range(3)]
# r·bK (r times an element of K, with Fraction coefficients, by the same formula as kMul)
def kMulF(a, b):
    den = lcm(*[x.denominator for x in a]) if a else 1
    ai = [int(x * den) for x in a]
    return [Fr(x, den) for x in kMul(ai, b)]
rbK = [kMulF(b, R5) for b in bK]
# T'_i = N·t_i = Σ_k Minv_ik·b_k
Tp = []
for i in range(3):
    z = [Fr(0)] * d
    for k in range(3):
        z = [a + b for a, b in zip(z, kq(Minv[i][k], bK[k], rbK[k]))]
    Tp.append(z)
dt = lcm(*[x.denominator for z in Tp for x in z])
T = [[int(x * dt) for x in z] for z in Tp]
RT = [kMul(R5, t) for t in T]
print('digits of dt', len(str(dt)), ' max digits of T', max(len(str(abs(x))) for t in T for x in t))


# ---- rowK of Lean (integers)
def rowK(j, l):
    A = ZERO
    for i in range(3):
        for m in range(3):
            w = qm(vg(normals[j], i), vg(verts[l], m))
            A = fadd(A, fadd(fsmul(k5 * w[0], RQ[3 * i + m]), fsmul(w[1], RRQ[3 * i + m])))
    B = ZERO
    for i in range(3):
        n = vg(normals[j], i)
        B = fadd(B, fadd(fsmul(k5 * n[0], T[i]), fsmul(n[1], RT[i])))
    return fadd(fadd(fsmul(2 * k5 * dt, A), fsmul(2 * k5 * dv, B)), fsmul(-(dn * dv * dt * k5), NS))


sg = {}
for j in range(len(normals)):
    for l in range(len(verts)):
        sg[(j, l)] = ksgn(rowK(j, l))
cnt = {s: sum(1 for v in sg.values() if v == s) for s in (0, -1, 1, None)}
print('signs of rows', cnt)
assert cnt[1] == 0 and cnt[None] == 0, [k for k, v in sg.items() if v not in (0, -1)]

# ---- Splitting face
RnK = []
for i in range(3):
    z = ZERO
    for m in range(3):
        e = vg(n0, m)
        z = fadd(z, fadd(fsmul(k5 * e[0], RQ[3 * i + m]), fsmul(e[1], RRQ[3 * i + m])))
    RnK.append(z)
FT = ksum([kMul(RnK[i], T[i]) for i in range(3)])
NN = kMul(NK, NK)
RNN = kMul(R5, NN)
faceK = fadd(fsmul(d0den, FT), fsmul(dn0 * dt, fadd(fsmul(k5 * d0num[0], NN), fsmul(d0num[1], RNN))))
fs = ksgn(faceK)
print('sign of the splitting face', fs, ' estimate of the value', mp.nstr(kv(faceK) / (k5 * dn0 * dt * Nv ** 2 * d0den), 10))
assert fs in (0, -1)

if '--write' not in sys.argv:
    sys.exit(0)

# ---- Output
L = lambda a: '[' + ', '.join(str(x) for x in a) + ']'
LL = lambda xs: '[\n  ' + ',\n  '.join(L(x) for x in xs) + ']'
hdr = '-- Generated by lean/tools/a12/gen_up_cubdod.py (A13 stage 2). Do not edit.\n'
NN_ = NN
data = hdr + f'''import PackLean.A12.Test.CubDodKD

/-! # A13 stage 2: the data of the feasible point of cubindod in `K`

`rq = rqList(W, U₀, U₁, U₂)` (entries of `N R*`), `rrq = r·rq`, `NK = N = W² + U₀² + U₁² + U₂²`, `NS = N·s0n`,
`T` (`t* = T/(dt·N)`), `rT = r·T`, `NN = N²`, `rNN = r·N²`, `FT = Σ_i (R* n0 scaled)_i·T_i`.  Checked in `CubDodUpZ`. -/

namespace PackLean.A12.Test.CubDodUpD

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

end PackLean.A12.Test.CubDodUpD
'''
(TEST / 'CubDodUpD.lean').write_text(data, encoding='utf8')

opens = '''open PackLean.A12 PackLean.A12.UpK PackLean.A12.Test.CubDodKD PackLean.A12.Test.CubDodUpD
open PackLean.D28 (fadd fsmul nth)
open PackLean.P1k.CubDodEq.PEq (Pe)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
z = hdr + f'''import PackLean.A12.Test.CubDodUpD
import PackLean.A12.UpK
import PackLean.P1k.CubDodEq.PEq

/-! A13 stage 2: the data of `CubDodUpD` is what it says (each one `decide +kernel` on `kMul`), and the face row is `≤ 0`. -/

namespace PackLean.A12.Test.CubDodUpZ
{opens}
theorem lens : rq.length = 9 ∧ rrq.length = 9 ∧ T.length = 3 ∧ rT.length = 3 ∧
    ((rq ++ rrq ++ T ++ rT ++ [NK, NS, NN, rNN, FT]).all fun e => e.length == Pf.length - 1) = true := by
  decide +kernel
theorem rq_eq : rq = rqF (kMul Pf) (nth gens 3 []) (nth gens 0 []) (nth gens 1 []) (nth gens 2 []) := by decide +kernel
theorem rrq_eq : rrq = rq.map (kMul Pf (nth gens 4 [])) := by decide +kernel
theorem NK_eq : NK = nF (kMul Pf) (nth gens 3 []) (nth gens 0 []) (nth gens 1 []) (nth gens 2 []) := by decide +kernel
theorem NS_eq : NS = kMul Pf NK s0n := by decide +kernel
theorem rT_eq : rT = T.map (kMul Pf (nth gens 4 [])) := by decide +kernel
theorem NN_eq : NN = kMul Pf NK NK := by decide +kernel
theorem rNN_eq : rNN = kMul Pf (nth gens 4 []) NN := by decide +kernel
theorem FT_eq : FT = ftF (kMul Pf) k5 Pe.nb rq rrq Pe.n0 T := by decide +kernel
theorem face : kle0 sqb (faceK k5 dt Pe.dn0 Pe.d0.den Pe.d0.num FT NN rNN) = true := by decide +kernel

end PackLean.A12.Test.CubDodUpZ
'''
(TEST / 'CubDodUpZ.lean').write_text(z, encoding='utf8')

CHR = 3
nr = len(normals)
(TEST / 'CubDodUpR').mkdir(exist_ok=True)
for c in range(0, nr, CHR):
    k = min(CHR, nr - c)
    r = hdr + f'''import PackLean.A12.Test.CubDodUpD
import PackLean.A12.UpK
import PackLean.P1k.CubDodEq.PEq

/-! A13 stage 2: the rows of the normals {c}–{c + k - 1} (all vertices) are `≤ 0`. -/

namespace PackLean.A12.Test.CubDodUpR.R{c // CHR:02d}
{opens}
theorem ok : rowsLe sqb k5 dt Pe.dv Pe.dn Pe.nb rq rrq T rT NS Pe.normals Pe.verts {c} {k} = true := by decide +kernel

end PackLean.A12.Test.CubDodUpR.R{c // CHR:02d}
'''
    (TEST / 'CubDodUpR' / f'R{c // CHR:02d}.lean').write_text(r, encoding='utf8')
print('wrote: CubDodUpD, CubDodUpZ, CubDodUpR/R00 to', f'R{(nr - 1) // CHR:02d}')
