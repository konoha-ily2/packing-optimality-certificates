"""NS5 stage 0: check of the neighbourhood when s* is determined by a width (the tube type with the width terms added). 12/02 06:20, Opus 5.5.

check_boxes of local_iv.py is used as it is; only the construction (build) is replaced. What is shown is the same as in local_iv:
for every R in the neighbourhood U, "w_max(R) >= s*" or "g_k(R, s*) <= 0 for all facets". Here only the first (the width) is used for acceptance
(the terms of the facets active with equality are left out; the interval expressions of the other facets are included as in local_iv, but they do not help in the width cases).

Coordinates (the 3 variables (z, u_a, u_b), in the same order as for the tube of local_iv; u = rho theta, theta on the boundary of the square):
  tube  (right tube, about the axis of the piece)  q = q* ⊗ (1, 0, 0, z) ⊗ (1, u1, u2, 0), width along the z-axis of the cube (i = 2)
  ltube (left tube, about the axis e of the cube)  q = (1, z·e) ⊗ (1, u on the 2 axes other than e) ⊗ q*, width along the axis e
In both cases the component along the axis e of the width does not depend on the turn z: for the right tube because R* = Rz(theta*) and Rz(z) do not change the z-component,
for the left tube because the rotation about the axis e applied from the left does not change the e-component. Hence
  (R(v - v'))_e - s* = [(1+z^2)·((T(u) d)_e - s*(1 + |u|^2))] / |q|^2, d = R*(v - v') (d = v - v' for the right tube),
and the part without u is (1+z^2)·((d)_e - s*) = 0 (d_e = s* is checked exactly with sympy).
All pairs (v, v') of vertices that give the maximum and the minimum along the axis e at R* are included; a box is accepted if the lower bound of (P - s*N)/rho is > 0 for one of them
(w_e(R) >= (R(v - v'))_e for every pair, so this is a valid bound from below).
Usage: python -X utf8 local_w.py CASE THETA_INDEX tube|ltube rho0 zw [e (axis 0/1/2 of ltube, default 1)]"""
import sys, time, json, itertools
import numpy as np
import sympy as sp
import local_iv as L
from local_iv import Poly, qmul, Mq, mpv, compile_poly, I, dn, up
import exact_upper as EU


def build(key, kth, kind, e):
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
    R_ex = sp.Matrix([[sp.cos(th), -sp.sin(th), 0], [sp.sin(th), sp.cos(th), 0], [0, 0, 1]])
    V_iv = [[mpv(c) for c in v] for v in Vx]
    A_iv = [([mpv(c) for c in a], mpv(b)) for a, b in faces]
    s_iv = mpv(sstar)
    nv = 3
    one, zero = Poly.const(1, nv), Poly.const(0, nv)
    qs = tuple(Poly.const(c, nv) for c in (mpv(sp.cos(th / 2)), 0, 0, mpv(sp.sin(th / 2))))
    z, ua, ub = (Poly.var(j, nv) for j in range(3))
    if kind == 'tube':
        e = 2
        q = qmul(qmul(qs, (one, zero, zero, z)), (one, ua, ub, zero))
    else:
        oth = [j for j in range(3) if j != e]
        rotv = [zero] * 3; rotv[e] = z
        tilt = [zero] * 3; tilt[oth[0]] = ua; tilt[oth[1]] = ub
        q = qmul(qmul((one, *rotv), (one, *tilt)), qs)
    M = Mq(q)
    N = q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]
    W = [[sum((M[i][j] * v[j] for j in range(3)), zero) for i in range(3)] for v in V_iv]
    An = [[sum((M[i][j] * a[j] for j in range(3)), zero) for i in range(3)] for a, _ in A_iv]
    nV = len(Vx)
    RV = [R_ex * sp.Matrix(v) for v in Vx]
    num = lambda x: float(sp.N(x, 30))
    RVf = [[num(RV[v][i]) for i in range(3)] for v in range(nV)]
    xs = [RVf[v][e] for v in range(nV)]
    assert abs(max(xs) - min(xs) - float(sstar)) < 1e-9, ('the width along the axis e is not s*', max(xs) - min(xs), float(sstar))
    top = [v for v in range(nV) if xs[v] > max(xs) - 1e-9]
    bot = [v for v in range(nV) if xs[v] < min(xs) + 1e-9]
    pieces_w = []
    for v in top:
        for v2 in bot:
            assert EU.sign(RV[v][e] - RV[v2][e] - sstar) == 0
            P = W[v][e] - W[v2][e] - N * s_iv
            for kk, c in P.d.items():       # the part without u (terms in z only) contains 0 in intervals (that it is exactly 0 follows from the formula above and sign)
                if sum(kk[1:]) == 0: assert 0 in c, ('a term without u is not 0', kk, c)
            pieces_w.append(P)
    # only the facets that are not active (g_k < 0 at R*) are included, by interval expressions. The other facets are left out (fok is set to false).
    RA = [R_ex * sp.Matrix(a) for a, _ in faces]
    inactive, blocked = [], 0
    for k, (a, b) in enumerate(faces):
        RAf = [num(RA[k][i]) for i in range(3)]
        gk = sum(abs(RAf[i]) * float(sstar) / 2 + min(RAf[i] * RVf[v][i] for v in range(nV)) for i in range(3)) - float(b)
        if gk < -1e-9: inactive.append(k)
        else: blocked += 1
    pieces_f = [dict(k=-1, branches=[[]], signs=[])] if blocked else []
    return dict(M=M, N=N, V_iv=V_iv, A_iv=A_iv, s_iv=s_iv, An=An), pieces_w, pieces_f, inactive, (top, bot)


def verify(key, kth, kind, rho0, zw, e=1, maxbox=3_000_000):
    t0 = time.time()
    S, pw, pf, inactive, (top, bot) = build(key, kth, kind, e)
    t_build = time.time() - t0
    W_terms = [compile_poly(P) for P in pw]
    F_terms = [dict(k=f['k'], signs=[], branches=f['branches']) for f in pf]
    M_terms = [[compile_poly(S['M'][i][j]) for j in range(3)] for i in range(3)]
    N_terms = compile_poly(S['N'])
    V = I(dn(np.array([[float(c.a) for c in v] for v in S['V_iv']])), up(np.array([[float(c.b) for c in v] for v in S['V_iv']])))
    A = I(dn(np.array([[float(c.a) for c in a] for a, _ in S['A_iv']])), up(np.array([[float(c.b) for c in a] for a, _ in S['A_iv']])))
    Bv = I(dn(np.array([float(b.a) for _, b in S['A_iv']])), up(np.array([float(b.b) for _, b in S['A_iv']])))
    s_hi = up(float(S['s_iv'].b))
    ctx = ('tube', W_terms, F_terms, M_terms, N_terms, V, A, Bv, s_hi, inactive)
    regions = [(ax, sg) for ax in range(2) for sg in (-1.0, 1.0)]
    lo0 = np.array([[-zw, 0.0, -1.0]]); hi0 = np.array([[zw, rho0, 1.0]])
    nbox = 0; fails = []
    for reg in regions:
        stack = [(lo0.copy(), hi0.copy())]
        while stack:
            a, b = stack.pop()
            if len(a) > 20000:
                stack.append((a[20000:], b[20000:])); a, b = a[:20000], b[:20000]
            acc = L.check_boxes(reg, a, b, ctx)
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
    return dict(key=key, kind=kind, axis=(2 if kind == 'tube' else e), kth=kth, rho0=rho0, zw=zw, ok=not fails, nbox=nbox,
                sec=round(time.time() - t0, 1), build_sec=round(t_build, 1), n_pairs=len(pw), n_top=len(top), n_bot=len(bot),
                n_inactive=len(inactive), fails=fails[:2])


if __name__ == '__main__':
    key, kth, kind, rho0, zw = sys.argv[1], int(sys.argv[2]), sys.argv[3], float(sys.argv[4]), float(sys.argv[5])
    e = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    print(json.dumps(verify(key, kth, kind, rho0, zw, e), ensure_ascii=False), flush=True)
