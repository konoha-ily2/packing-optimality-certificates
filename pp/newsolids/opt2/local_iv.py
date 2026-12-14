"""NS5 stage 0: check of the neighbourhood of the rotation R* that gives s* (near equality in the centre lemma). 12/02.

What is shown (on the neighbourhood U): for every R in U,
    w_max(R) >= s* (cannot be placed in a cube of side s < s*)  or  g_k(R, s*) <= 0 for all facets k.
g_k(R,s) = Sum_i [ |a_ki| s/2 + min_v a_ki (R v)_i ] - b_k is the value at the corner of the box of admissible translations that goes furthest beyond facet k;
it is strictly increasing in s, so if g_k(R,s*) <= 0 then for s < s* the box lies in int RP (the origin is in the interior of the piece).

Coordinates of the neighbourhood: R = M(q)/|q|^2,
  point type  q = q* ⊗ (1, u1, u2, u3), u = rho theta (theta on the surface of the cube [-1,1]^3, rho = |u|_inf in [0, rho0])
  tube type   q = q* ⊗ (1, 0, 0, z) ⊗ (1, u1, u2, 0), (u1,u2) = rho theta (theta on the boundary of the square), z is the turn about the axis
In every quantity the numerator is a polynomial in q and the denominator a power of |q|^2 (> 0), so the sign is that of the numerator polynomial P.

A facet active with equality (g_k(R*) = 0) is bounded from above by choosing one vertex for each axis (min_v is replaced by the chosen v):
  axes with a_ki(R*) != 0: |a_ki| = sign·a_ki (that the sign does not change on the box is checked in intervals).
  axes with a_ki(R*) = 0: both branches of |a| = max(a, -a) (the choice of vertices may depend on the branch).
Then g_k <= max_branch min_choice P(u)/|q|^4. The part of P without u (a constant for the point type, a polynomial in z for the tube type) is
exactly 0 (sympy; for the tube it is 0 at 9 rational values of z, hence identically 0, its degree being at most 4), so
P/rho = Sum c_alpha rho^{|alpha_u|-1} theta^alpha z^beta can be evaluated in intervals.
The widths are treated in the same way: w_i(R) >= (R(v - v'))_i, and for the pairs with equality (P - s* N)/rho (used for the point type only).
Acceptance of a box: [lower bound of P/rho > 0 for one of the active widths] or [for all active facets, every branch has a choice with upper bound of P/rho < 0,
 and the facets that are not active have upper bound of g_k < 0 in intervals]. At the point of equality itself (rho = 0), g = 0 <= 0 suffices.

The coefficients are enclosed by expanding the polynomials in mpmath intervals (40 digits), then moved to float intervals (centre_iv.I, rounded outwards).
Usage: python -X utf8 local_iv.py CASE THETA_INDEX(theta* = k·pi/720, theta_deg×4 of exact_upper) TYPE(point|tube) rho0 [width of z]"""
import sys, time, json, itertools
import numpy as np
import mpmath as mp
import sympy as sp
from centre_iv import I, dn, up
import exact_upper as EU

mp.mp.dps = 40
iv = mp.iv
iv.dps = 40


# ---------------------------------------------------------------- polynomials (coefficients are mpmath intervals)
class Poly:
    def __init__(s, d=None, nv=3):
        s.d = d or {}; s.nv = nv

    @staticmethod
    def const(c, nv): return Poly({(0,) * nv: iv.mpf(c)}, nv)

    @staticmethod
    def var(j, nv):
        e = [0] * nv; e[j] = 1
        return Poly({tuple(e): iv.mpf(1)}, nv)

    def __add__(a, b):
        if not isinstance(b, Poly): b = Poly.const(b, a.nv)
        d = dict(a.d)
        for k, v in b.d.items(): d[k] = d.get(k, 0) + v
        return Poly(d, a.nv)
    __radd__ = __add__

    def __neg__(a): return Poly({k: -v for k, v in a.d.items()}, a.nv)
    def __sub__(a, b): return a + (-b if isinstance(b, Poly) else Poly.const(-iv.mpf(b), a.nv))

    def __mul__(a, b):
        if not isinstance(b, Poly):
            b = iv.mpf(b)
            return Poly({k: v * b for k, v in a.d.items()}, a.nv)
        d = {}
        for k1, v1 in a.d.items():
            for k2, v2 in b.d.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                d[k] = d.get(k, 0) + v1 * v2
        return Poly(d, a.nv)
    __rmul__ = __mul__


def qmul(p, q):
    w1, x1, y1, z1 = p; w2, x2, y2, z2 = q
    return (w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2, w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
            w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2, w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2)


def Mq(q):
    w, x, y, z = q
    return [[w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
            [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
            [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z]]


def compile_poly(P):
    """List of terms [(exponents, lo, hi)] (float, 1 ulp outwards)."""
    out = []
    for k, c in P.d.items():
        lo, hi = dn(float(c.a)), up(float(c.b))
        if float(c.a) == 0 and float(c.b) == 0: continue
        out.append((k, lo, hi))
    return out


def ipow(x, k):
    if k == 0: return I(np.ones_like(x.lo))
    if k == 1: return x
    if k % 2 == 0: return ipow(x.sq(), k // 2)
    return x * ipow(x, k - 1)


def eval_div(kind, terms, rho, th, z):
    """Sum c rho^{|alpha_u|-1} theta^alpha z^beta (terms without u are dropped = already checked to be exactly 0)."""
    acc = None; cache = {}
    def pw(name, x, e):
        if (name, e) not in cache: cache[(name, e)] = ipow(x, e)
        return cache[(name, e)]
    for k, lo, hi in terms:
        ku, kz = (k, ()) if kind == 'point' else (k[1:], k[:1])
        du = sum(ku)
        if du == 0: continue
        t = I(np.full_like(rho.lo, lo), np.full_like(rho.lo, hi))
        if du > 1: t = t * pw('r', rho, du - 1)
        for j, e in enumerate(ku):
            if e: t = t * pw('t%d' % j, th[j], e)
        for j, e in enumerate(kz):
            if e: t = t * pw('z', z, e)
        acc = t if acc is None else acc + t
    return acc


def eval_full(terms, vars_):
    acc = None; cache = {}
    for k, lo, hi in terms:
        t = I(np.full_like(vars_[0].lo, lo), np.full_like(vars_[0].lo, hi))
        for j, e in enumerate(k):
            if e:
                if (j, e) not in cache: cache[(j, e)] = ipow(vars_[j], e)
                t = t * cache[(j, e)]
        acc = t if acc is None else acc + t
    return acc


# ---------------------------------------------------------------- construction
def mpv(e):
    v = sp.N(e, 50)
    return iv.mpf([str(v - sp.Float('1e-45', 50)), str(v + sp.Float('1e-45', 50))])


ZS = sp.Symbol('Z')


def spin_poly(R_ex, Vx, a, b, combo, vsel, s2):
    """Tube type: the numerator P0(z) at u = 0 (only the turn z about the axis), exactly (a polynomial of degree at most 4 in z).
    If the first m coefficients are exactly 0, then P0 = z^m Q0(z). Returns (m, list of intervals for the coefficients of Q0), or (None, None) if identically 0."""
    Z = ZS
    Ru = R_ex * sp.Matrix([[1 - Z ** 2, -2 * Z, 0], [2 * Z, 1 - Z ** 2, 0], [0, 0, 1 + Z ** 2]])
    RA = Ru * sp.Matrix(a)
    P0 = sum(RA[i] * (combo[i][0] * s2 * (1 + Z ** 2) + (Ru * sp.Matrix(Vx[vsel[i]]))[i]) for i in range(3)) - b * (1 + Z ** 2) ** 2
    co = sp.Poly(sp.expand(P0), Z).all_coeffs()[::-1]
    m = 0
    while m < len(co) and EU.sign(co[m]) == 0:
        m += 1
    if m == len(co):
        return (None, None)
    return (m, [mpv(c) for c in co[m:]])


def build(key, kth, kind):
    sstar = sp.sympify(EU.run(key)['s_star'])
    Vx = EU.piece(key)
    Vf = np.array([[float(c) for c in v] for v in Vx])
    F = EU.faces_float(Vf)
    th = sp.pi * kth / 720
    faces = []
    for a_f, b_f, simp in F:
        p0, p1, p2 = (sp.Matrix(Vx[j]) for j in simp)
        nrm = (p1 - p0).cross(p2 - p0)
        if float(sum(nrm[j] * a_f[j] for j in range(3))) < 0: nrm = -nrm
        faces.append((list(nrm), nrm.dot(p0)))
    Rz = lambda t: sp.Matrix([[sp.cos(t), -sp.sin(t), 0], [sp.sin(t), sp.cos(t), 0], [0, 0, 1]])
    R_ex = Rz(th)
    V_iv = [[mpv(c) for c in v] for v in Vx]
    A_iv = [([mpv(c) for c in a], mpv(b)) for a, b in faces]
    s_iv = mpv(sstar)
    nv = 3
    qs = tuple(Poly.const(c, nv) for c in (mpv(sp.cos(th / 2)), 0, 0, mpv(sp.sin(th / 2))))
    one, zero = Poly.const(1, nv), Poly.const(0, nv)
    if kind == 'point':
        u = [Poly.var(j, nv) for j in range(3)]
        q = qmul(qs, (one, u[0], u[1], u[2]))
    else:
        z, u1, u2 = (Poly.var(j, nv) for j in range(3))
        q = qmul(qmul(qs, (one, zero, zero, z)), (one, u1, u2, zero))
    M = Mq(q)
    N = q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]
    W = [[sum((M[i][j] * v[j] for j in range(3)), zero) for i in range(3)] for v in V_iv]
    An = [[sum((M[i][j] * a[j] for j in range(3)), zero) for i in range(3)] for a, _ in A_iv]

    nV = len(Vx)
    RV = [R_ex * sp.Matrix(v) for v in Vx]
    RA = [R_ex * sp.Matrix(a) for a, _ in faces]
    s2 = sstar / 2
    num = lambda e: float(sp.N(e, 30))
    RVf = [[num(RV[v][i]) for i in range(3)] for v in range(nV)]
    pieces_w, pieces_f, inactive = [], [], []
    if kind == 'point':
        for i in range(3):
            xs = [RVf[v][i] for v in range(nV)]
            if max(xs) - min(xs) < float(sstar) - 1e-12: continue
            for v in [v for v in range(nV) if xs[v] > max(xs) - 1e-12]:
                for v2 in [v for v in range(nV) if xs[v] < min(xs) + 1e-12]:
                    assert EU.sign(RV[v][i] - RV[v2][i] - sstar) == 0
                    pieces_w.append(W[v][i] - W[v2][i] - N * s_iv)
    for k, (a, b) in enumerate(faces):
        RAf = [num(RA[k][i]) for i in range(3)]
        gk = sum(abs(RAf[i]) * float(sstar) / 2 + min(RAf[i] * RVf[v][i] for v in range(nV)) for i in range(3)) - float(b)
        if gk < -1e-9:
            inactive.append(k); continue
        if gk > 1e-9:                 # at R* the corner is outside the facet (width type): this neighbourhood is accepted only by the width
            pieces_f.append(dict(k=k, branches=[[]], signs=[])); continue
        axes = []
        for i in range(3):
            xs = [RVf[v][i] for v in range(nV)]
            if abs(RAf[i]) < 1e-12:
                assert EU.sign(RA[k][i]) == 0
                axes.append([(1, [v for v in range(nV) if abs(xs[v] - min(xs)) < 1e-12], None),
                             (-1, [v for v in range(nV) if abs(xs[v] - max(xs)) < 1e-12], None)])
            else:
                sg = 1 if RAf[i] > 0 else -1
                ys = [RAf[i] * x for x in xs]
                axes.append([(sg, [v for v in range(nV) if abs(ys[v] - min(ys)) < 1e-12], sg)])
        branches = []
        for combo in itertools.product(*axes):
            choices = []
            for vsel in itertools.product(*[c[1] for c in combo]):
                ex = sum(RA[k][i] * (combo[i][0] * s2 + RV[vsel[i]][i]) for i in range(3)) - b
                assert EU.sign(ex) == 0, ('not an equality', k, combo, vsel)
                spin = spin_poly(R_ex, Vx, a, b, combo, vsel, s2) if kind == 'tube' else None
                P = zero
                for i in range(3):
                    P = P + An[k][i] * (N * (s_iv * combo[i][0] / 2) + W[vsel[i]][i])
                P = P - N * N * A_iv[k][1]
                choices.append((P, spin))
            branches.append(choices)
        fixed = [(i, axes[i][0][2]) for i in range(3) if axes[i][0][2] is not None]
        pieces_f.append(dict(k=k, branches=branches, signs=fixed))
    # the interval of the part without u contains 0 (that it is exactly 0 was checked with sympy above)
    for P in pieces_w + [c[0] for f in pieces_f for br in f['branches'] for c in br]:
        for kk, c in P.d.items():
            if kind == 'tube': continue
            ku = kk if kind == 'point' else kk[1:]
            if sum(ku) == 0: assert 0 in c, ('the constant term is not 0', kk, c)
    return dict(M=M, N=N, V_iv=V_iv, A_iv=A_iv, s_iv=s_iv, An=An), pieces_w, pieces_f, inactive


def verify(key, kth, kind, rho0, zw=1.0, maxbox=3_000_000):
    t0 = time.time()
    S, pw, pf, inactive = build(key, kth, kind)
    t_build = time.time() - t0
    W_terms = [compile_poly(P) for P in pw]
    F_terms = [dict(k=f['k'], signs=[(i, sg, compile_poly(S['An'][f['k']][i])) for i, sg in f['signs']],
                    branches=[[(compile_poly(P), sp_) for P, sp_ in br] for br in f['branches']]) for f in pf]
    M_terms = [[compile_poly(S['M'][i][j]) for j in range(3)] for i in range(3)]
    N_terms = compile_poly(S['N'])
    V = I(dn(np.array([[float(c.a) for c in v] for v in S['V_iv']])), up(np.array([[float(c.b) for c in v] for v in S['V_iv']])))
    A = I(dn(np.array([[float(c.a) for c in a] for a, _ in S['A_iv']])), up(np.array([[float(c.b) for c in a] for a, _ in S['A_iv']])))
    Bv = I(dn(np.array([float(b.a) for _, b in S['A_iv']])), up(np.array([float(b.b) for _, b in S['A_iv']])))
    s_hi = up(float(S['s_iv'].b))
    ctx = (kind, W_terms, F_terms, M_terms, N_terms, V, A, Bv, s_hi, inactive)
    if kind == 'point':
        regions = [(ax, sg) for ax in range(3) for sg in (-1.0, 1.0)]
        lo0 = np.array([[0.0, -1.0, -1.0]]); hi0 = np.array([[rho0, 1.0, 1.0]])
    else:
        regions = [(ax, sg) for ax in range(2) for sg in (-1.0, 1.0)]
        lo0 = np.array([[-zw, 0.0, -1.0]]); hi0 = np.array([[zw, rho0, 1.0]])
    nbox = 0; fails = []
    for reg in regions:
        stack = [(lo0.copy(), hi0.copy())]
        while stack:
            a, b = stack.pop()
            if len(a) > 20000:
                stack.append((a[20000:], b[20000:])); a, b = a[:20000], b[:20000]
            acc = check_boxes(reg, a, b, ctx)
            nbox += len(a)
            a, b = a[~acc], b[~acc]
            if len(a) == 0: continue
            rel = (b - a) / (hi0 - lo0)
            if rel.max() < 1e-6 or nbox > maxbox:
                fails.append(dict(reg=reg, lo=a[0].tolist(), hi=b[0].tolist(), n=len(a)))
                break
            kk = rel.argmax(1); ix = np.arange(len(a))
            mid = (a[ix, kk] + b[ix, kk]) / 2
            b1 = b.copy(); b1[ix, kk] = mid
            a2 = a.copy(); a2[ix, kk] = mid
            stack.append((np.concatenate([a, a2]), np.concatenate([b1, b])))
    return dict(key=key, kind=kind, kth=kth, rho0=rho0, zw=zw if kind == 'tube' else None, ok=not fails, nbox=nbox,
                sec=round(time.time() - t0, 1), build_sec=round(t_build, 1), n_width=len(pw),
                active_faces=[f['k'] for f in pf], n_branch=[len(f['branches']) for f in pf],
                n_inactive=len(inactive), fails=fails[:2])


def check_boxes(reg, a, b, ctx):
    kind, W_terms, F_terms, M_terms, N_terms, V, A, Bv, s_hi, inactive = ctx
    ax, sg = reg
    if kind == 'point':
        rho = I(a[:, 0], b[:, 0]); z = None
        others = [j for j in range(3) if j != ax]
        th = [None] * 3
        th[ax] = I(np.full(len(a), sg))
        th[others[0]] = I(a[:, 1], b[:, 1]); th[others[1]] = I(a[:, 2], b[:, 2])
        full_vars = [rho * th[j] for j in range(3)]
    else:
        z = I(a[:, 0], b[:, 0]); rho = I(a[:, 1], b[:, 1])
        th = [None] * 2
        th[ax] = I(np.full(len(a), sg))
        th[1 - ax] = I(a[:, 2], b[:, 2])
        full_vars = [z] + [rho * th[j] for j in range(2)]
    wok = np.zeros(len(a), bool)
    for t in W_terms:
        wok |= eval_div(kind, t, rho, th, z).lo > 0
    fok = np.ones(len(a), bool)
    for f in F_terms:
        for i, sgn, t in f['signs']:
            v = eval_full(t, full_vars)
            fok &= (v.lo > 0) if sgn > 0 else (v.hi < 0)
        for br in f['branches']:
            ok_br = np.zeros(len(a), bool)
            for t, spin in br:
                G = eval_div(kind, t, rho, th, z)
                if spin is None or spin[0] is None:      # point type, or identically 0 along the turn
                    ok_br |= G.hi < 0
                    continue
                m, Q0 = spin
                Qv = None
                for j, c in enumerate(Q0):
                    term = I(np.full(len(a), dn(float(c.a))), np.full(len(a), up(float(c.b))))
                    if j: term = term * ipow(z, j)
                    Qv = term if Qv is None else Qv + term
                if m % 2 == 0:
                    cert = Qv.hi < 0
                else:
                    cert = ((z.lo >= 0) & (Qv.hi < 0)) | ((z.hi <= 0) & (Qv.lo > 0))
                tot = ipow(z, m) * Qv + rho * G
                ok_br |= (cert & (G.hi < 0)) | (tot.hi < 0)
            fok &= ok_br
    if inactive:
        iN = eval_full(N_terms, full_vars).recip_pos()
        R = [[eval_full(M_terms[i][j], full_vars) * iN for j in range(3)] for i in range(3)]
        R = [[I(np.maximum(R[i][j].lo, -1.0), np.minimum(R[i][j].hi, 1.0)) for j in range(3)] for i in range(3)]
        mx, mn = [], []
        for i in range(3):
            acc = None
            for j in range(3):
                t = R[i][j][:, None] * I(V.lo[None, :, j], V.hi[None, :, j])
                acc = t if acc is None else acc + t
            mx.append(I(acc.lo.max(1), acc.hi.max(1))); mn.append(I(acc.lo.min(1), acc.hi.min(1)))
        w = [mx[i] - mn[i] for i in range(3)]
        cen = [(mx[i] + mn[i]) * 0.5 for i in range(3)]
        hh = [(s_hi - w[i]) * 0.5 for i in range(3)]
        hh = [I(np.maximum(h.lo, 0.0), np.maximum(h.hi, 0.0)) for h in hh]
        for k in inactive:
            g = -I(Bv.lo[k], Bv.hi[k])
            for i in range(3):
                ak = None
                for j in range(3):
                    t = R[i][j] * I(A.lo[k, j], A.hi[k, j])
                    ak = t if ak is None else ak + t
                g = g + ak * cen[i] + ak.abs() * hh[i]
            fok &= g.hi < 0
    return wok | fok


if __name__ == '__main__':
    key, kth, kind, rho0 = sys.argv[1], int(sys.argv[2]), sys.argv[3], float(sys.argv[4])
    zw = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
    print(json.dumps(verify(key, kth, kind, rho0, zw), ensure_ascii=False), flush=True)
