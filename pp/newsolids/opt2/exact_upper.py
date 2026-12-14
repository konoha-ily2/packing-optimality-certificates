"""NS5 stage 0: builds the configuration of 2 pieces at s* itself in exact numbers and checks it (upper bound s_opt <= s*). 12/02.

Construction (the configuration of equality in the centre lemma): the axis of the piece is the z-axis of the cube, and the piece is turned about it by theta (R = Rz(theta)).
In the cube of side s (centre at the origin) the admissible translations t form a box, axis by axis; the box of -t is cen + Prod[-h_i, h_i], h_i = (s - w_i)/2.
If its corner c = cen + sigma∘h is not in the interior of R P, then the piece A = R P - c (that is, t = -c) lies in the cube and the origin is not in the interior of A.
So for a facet k with a_k·c >= b_k we have A in {a_k·y <= 0} and -A in {a_k·y >= 0} (reflection in the origin;
the container is centrally symmetric). Prisms and antiprisms have a mirror symmetry, so -P is a rotated copy of P and -A is also a placement of the same piece.
-> two pieces fit in the cube of side s with disjoint interiors.

theta is chosen by a one-dimensional floating-point scan (steps of 0.25 degrees) as the angle that minimises s_c(Rz(theta)), and is then set exactly to theta = k·pi/720.
s* is the exact expression obtained by solving a_k·(cen + sigma∘(s - w)/2) = b_k for s, for the active corner sigma and facet k (or the width s = w_max).
The checks use exact numbers of sympy: whether a number is 0 is decided by its minimal polynomial, the sign by a value with 60 digits (only after it is known not to be 0).

Usage: python -X utf8 exact_upper.py CASE ... (CASE is pr{n}[l{L}] or ap{n})"""
import sys, re, json, os
import numpy as np
import sympy as sp
from scipy.spatial import ConvexHull

X = sp.Symbol('X')
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../..'))


def piece(key):
    m = re.match(r'(pr|ap)(\d+)(l(\d+))?$', key)
    kind, n = m.group(1), int(m.group(2))
    r = 1 / (2 * sp.sin(sp.pi / n))
    if kind == 'pr':
        L = {None: sp.Integer(1), '15': sp.Rational(3, 2), '2': sp.Integer(2), '3': sp.Integer(3)}[m.group(4)]
        V = [(r * sp.cos(2 * sp.pi * k / n), r * sp.sin(2 * sp.pi * k / n), z) for k in range(n) for z in (L / 2, -L / 2)]
    else:
        h = sp.sqrt(1 - 2 * r * r * (1 - sp.cos(sp.pi / n)))
        V = [(r * sp.cos(2 * sp.pi * k / n), r * sp.sin(2 * sp.pi * k / n), h / 2) for k in range(n)]
        V += [(r * sp.cos(sp.pi * (2 * k + 1) / n), r * sp.sin(sp.pi * (2 * k + 1) / n), -h / 2) for k in range(n)]
    return [tuple(sp.nsimplify(c) if c.is_Rational else c for c in v) for v in V]


def faces_float(Vf):
    h = ConvexHull(Vf)
    pl = {}
    for simp, eq in zip(h.simplices, h.equations):
        key = tuple(np.round(eq, 9))
        if key not in pl:
            pl[key] = (eq[:3], -eq[3], tuple(simp))
    return list(pl.values())


def sc_float(Vf, F, th):
    c, s = np.cos(th), np.sin(th)
    R = np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.0]])
    W = Vf @ R.T
    mx, mn = W.max(0), W.min(0); wid = mx - mn; cen = (mx + mn) / 2
    lo = wid.max(); best, arg = np.inf, None
    for sg in np.array(np.meshgrid([-1, 1], [-1, 1], [-1, 1])).T.reshape(-1, 3):
        x0 = cen + sg * (lo - wid) / 2
        for k, (a, b, _) in enumerate(F):
            an = R @ a
            a0, a1 = an @ x0, an @ (sg / 2)
            if a0 > b + 1e-12:
                return lo, ('width', tuple(int(x) for x in sg), k)
            if a1 > 1e-14:
                v = lo + (b - a0) / a1
                if v < best: best, arg = v, ('face', tuple(int(x) for x in sg), k)
    return best, arg


def is_zero(e):
    e = sp.nsimplify(e) if e.is_number and e.is_Rational else e
    return sp.minimal_polynomial(e, X) == X


def sign(e):
    """Exact sign: 0 by the minimal polynomial; otherwise by a value with 60 digits."""
    v = sp.N(e, 60)
    if abs(v) > sp.Float('1e-40'):
        return 1 if v > 0 else -1
    if is_zero(e):
        return 0
    raise RuntimeError('sign not decided')


def run(key, closed=None):
    V = piece(key)
    Vf = np.array([[float(c) for c in v] for v in V])
    F = faces_float(Vf)
    ths = np.arange(0, 360 * 4) * np.pi / 720         # steps of 0.25 degrees
    vals = np.array([sc_float(Vf, F, t)[0] for t in ths])
    smin = vals.min()
    kk = int(np.flatnonzero(vals <= smin + 1e-9)[0])
    thf = ths[kk]
    sfl, arg = sc_float(Vf, F, thf)
    th = sp.pi * kk / 720
    c, s_ = sp.cos(th), sp.sin(th)
    R = sp.Matrix([[c, -s_, 0], [s_, c, 0], [0, 0, 1]])
    W = [R * sp.Matrix(v) for v in V]
    # maximum and minimum for each axis (indices chosen in floating point, checked with the exact values)
    Wf = Vf @ np.array([[np.cos(thf), -np.sin(thf), 0], [np.sin(thf), np.cos(thf), 0], [0, 0, 1]]).T
    mx, mn = [], []
    for i in range(3):
        imx, imn = int(Wf[:, i].argmax()), int(Wf[:, i].argmin())
        for j in range(len(W)):
            assert sign(W[imx][i] - W[j][i]) >= 0 and sign(W[j][i] - W[imn][i]) >= 0
        mx.append(W[imx][i]); mn.append(W[imn][i])
    wid = [sp.simplify(mx[i] - mn[i]) for i in range(3)]
    cen = [(mx[i] + mn[i]) / 2 for i in range(3)]
    kind, sg, k = arg
    a_f, b_f, simp = F[k]
    # exact normal of facet k (before the turn): cross product of the triangle simp, oriented as the floating-point normal
    p0, p1, p2 = (sp.Matrix(V[j]) for j in simp)
    nrm = (p1 - p0).cross(p2 - p0)
    if float(sum(nrm[j] * a_f[j] for j in range(3))) < 0: nrm = -nrm
    bk = nrm.dot(p0)
    for j in range(len(V)):                            # the facet supports the piece (exactly)
        assert sign(bk - nrm.dot(sp.Matrix(V[j]))) >= 0
    an = R * nrm
    S = sp.Symbol('S')
    if kind == 'width':
        sstar = max(wid, key=lambda e: float(e))
    else:
        corner = [cen[i] + sg[i] * (S - wid[i]) / 2 for i in range(3)]
        sstar = sp.solve(sp.Eq(sum(an[i] * corner[i] for i in range(3)), bk), S)[0]
    sstar = sp.radsimp(sp.simplify(sstar))
    # exact check of the configuration
    h = [(sstar - wid[i]) / 2 for i in range(3)]
    for i in range(3):
        assert sign(h[i]) >= 0, 'cannot be placed'
    corner = [cen[i] + sg[i] * h[i] for i in range(3)]
    gap = sum(an[i] * corner[i] for i in range(3)) - bk   # if >= 0, the corner is not in the interior
    sg_gap = sign(gap)
    assert sg_gap >= 0, 'the corner is in the interior'
    A = [[w[i] - corner[i] for i in range(3)] for w in W]
    half = sstar / 2
    for v in A:
        for i in range(3):
            assert sign(half - v[i]) >= 0 and sign(v[i] + half) >= 0, 'outside the cube'
    for v in A:                                          # A ⊂ {an·y ≤ 0}
        assert sign(-sum(an[i] * v[i] for i in range(3))) >= 0
    out = dict(key=key, theta_deg=kk / 4, kind=kind, corner=sg, s_star=str(sstar),
               s_star_num=str(sp.N(sstar, 20)), float_min=float(smin), gap_zero=(sg_gap == 0),
               minpoly=str(sp.minimal_polynomial(sstar, X)))
    if closed is not None:
        out['closed_form_equal'] = is_zero(sstar - closed)
    return out


CLOSED = {'pr6l2': (sp.sqrt(2) + 2 * sp.sqrt(6)) / 2, 'pr6l3': (sp.sqrt(2) + 2 * sp.sqrt(6)) / 2,
          'pr8l3': (4 + 3 * sp.sqrt(2)) / 2, 'pr3': sp.sqrt(6) / 2, 'ap6': (sp.sqrt(2) + sp.sqrt(6)) / 2,
          'pr5': 2, 'pr5l3': 3, 'pr6l15': 3, 'pr8l15': 3, 'pr8l2': 4, 'pr12l3': 6,
          'pr6': 2, 'pr8': 1 + sp.sqrt(2), 'pr12l2': 4, 'pr3l2': 2, 'pr3l15': sp.Rational(3, 2),
          'pr12': 2 + sp.sqrt(3), 'pr12l15': 2 + sp.sqrt(3)}

if __name__ == '__main__':
    for key in sys.argv[1:]:
        try:
            r = run(key, CLOSED.get(key))
        except Exception as e:
            r = dict(key=key, error=repr(e))
        print(json.dumps(r, ensure_ascii=False), flush=True)
