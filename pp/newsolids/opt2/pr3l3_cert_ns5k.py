"""(NS5k: the copy ns5g with kint and roots added. They write out the intervals of the components of K and the ends of the box (rationals). 12/02.
  Copy NS5g: remarks 1 and 2 of the review NS5d applied. pr3l3_cert.py is not changed. The pkl is only read, not written.
  The subcommand exact is not used; use factors (asserts on count_roots for each factor).)
NS5 stage 0: tool that shows that the optimum of pr3l3 (triangular prism, edge 1, height 3) for n=2 is s* (12/02 afternoon, written by Claude (Opus 5.5), before review).

local_iv.py, outer_iv.py and exact_upper.py are not changed; only the construction is added here.

The active set (found by a floating-point search in pr3l3_exact.py, not included here; one of the images of R*):
  width x = s (maximum v4, minimum v1), width z = s (maximum v0, minimum v3 and v5 together),
  y has slack, and the corner (the side of maximal y, sigma_y = +1) lies on the lateral facet (normal n4 = (1/2, -sqrt3/2, 0), b = 1/(2 sqrt3)).
With q = (1, x, y, z) (R = M(q)/|q|^2) there are 4 polynomial equations
  G1 = (M e_y)_z = 2(yz + x), G2 = (M(v4 - v1))_x - sN, G3 = (M(v0 - v3))_z - sN,
  G4 = 2 sqrt3·[(M n4)·p] - N^2 (p = (M(v4+v1)_x/2, M(v5+v2)_y/2 + (sN - M(v5-v2)_y)/2, M(v0+v3)_z/2)).

Subcommands
  exact  : (1) finds the minimal polynomial of s* (degree 16) by resultants. (2) Shows with Krawczyk's method a box (width about 1e-50) that contains exactly one root of G = 0.
           (3) Isolates which real root of the polynomial s* is, by a rational interval. (4) Checks the conditions of the upper-bound configuration (at s* itself) in intervals.
  local rho0          : checks the neighbourhood of R* (point type q = q*⊗(1,u), |u|_inf <= rho0) with check_boxes of local_iv.
  outer rho0 [maximal number of boxes] : outside the neighbourhood (built as outer_iv; R* is not of the form Rz, so Rs is made from q*).
The results are appended to pr3l3_runs.jsonl, one line each."""
import sys, time, json, pickle, os
import numpy as np
import mpmath as mp
import sympy as sp

LO = lambda v: mp.make_mpf(v._mpi_[0])
HI = lambda v: mp.make_mpf(v._mpi_[1])

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'pr3l3_runs_ns5k.jsonl')   # NS5k: another name (ns5g and the earlier pr3l3_runs.jsonl are kept)
X, Y, Z, S, RR = sp.symbols('x y z s r')       # r = √3
HALF, T32 = sp.Rational(1, 2), sp.Rational(3, 2)
VS = [(1 / RR, 0, T32), (1 / RR, 0, -T32), (-1 / (2 * RR), HALF, T32), (-1 / (2 * RR), HALF, -T32),
      (-1 / (2 * RR), -HALF, T32), (-1 / (2 * RR), -HALF, -T32)]
N4 = (HALF, -RR / 2, 0)
# facets (coordinates of the piece): upper, lower, 3 lateral. b is the distance from the origin.
FACES = [((0, 0, 1), T32), ((0, 0, -1), T32), ((HALF, RR / 2, 0), 1 / (2 * RR)), ((-1, 0, 0), 1 / (2 * RR)),
         ((HALF, -RR / 2, 0), 1 / (2 * RR))]
KF = 4   # the facet active with equality
# floating-point starting point (the value of findroot in pr3l3_exact.py, not included here)
X0 = ('1.66459513840789301381156917905', '-0.436393803442803669987264973423', '3.81443348937484308363118430397',
      '2.6750939013395603092333292373020932048755284201134')
POLY16 = (36922775409, 0, -1469419328832, 0, 24279313097620, 0, -216509009778208, 0, 1134014707688278, 0,
          -3540332536407936, 0, 6309122517499572, 0, -5684741710289568, 0, 1853020188851841)


def Msym(x, y, z, w=1):
    return sp.Matrix([[w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
                      [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
                      [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z]])


def system():
    """G1..G4 as polynomials in x, y, z, s, r (the denominators r are cleared)."""
    M = Msym(X, Y, Z); Nq = 1 + X * X + Y * Y + Z * Z
    MV = [M * sp.Matrix(v) for v in VS]
    G1 = sp.expand((M * sp.Matrix([0, 1, 0]))[2])
    G2 = sp.expand(((MV[4] - MV[1])[0] - S * Nq) * RR)
    G3 = sp.expand(((MV[0] - MV[3])[2] - S * Nq) * RR)
    a = M * sp.Matrix(N4)
    p = [(MV[4] + MV[1])[0] / 2, (MV[5] + MV[2])[1] / 2 + (S * Nq - (MV[5] - MV[2])[1]) / 2, (MV[0] + MV[3])[2] / 2]
    G4 = sp.expand(sum(a[i] * p[i] for i in range(3)) * 2 * RR - Nq ** 2)
    red = lambda e: sp.expand(sp.rem(sp.Poly(sp.expand(e), RR), sp.Poly(RR ** 2 - 3, RR)).as_expr())
    return [red(G) for G in (G1, G2, G3, G4)]


def norm_r(e):
    c0 = e.subs(RR, 0); c1 = sp.expand((e - c0) / RR)
    return sp.expand(c0 ** 2 - 3 * c1 ** 2)


CNT = {}


def eliminate():
    """Substitute x = -yz (G1), eliminate s = P/(N r) by G2 to get 2 equations in y and z -> eliminate y to get an equation in z -> the equation of s."""
    t0 = time.time()
    G1, G2, G3, G4 = system()
    sub = {X: -Y * Z}
    Nq = sp.expand((1 + X * X + Y * Y + Z * Z).subs(sub))
    g2, g3, g4 = (sp.expand(G.subs(sub)) for G in (G2, G3, G4))
    red = lambda e: sp.expand(sp.rem(sp.Poly(sp.expand(e), RR), sp.Poly(RR ** 2 - 3, RR)).as_expr())
    A = red(g3 - g2)                                  # free of s (both contain -s N r)
    assert sp.Poly(A, S).degree() <= 0
    # g2 = P - s N r = 0 -> s = P/(N r). g4 is linear in s, so substitute s and clear the denominator
    P = sp.expand(g2 + S * Nq * RR)
    assert sp.Poly(P, S).degree() <= 0
    c1 = g4.coeff(S, 1); c0 = sp.expand(g4 - c1 * S)
    B = red(sp.expand(c1 * P + c0 * Nq * RR) * RR)   # (c1 P/(N r) + c0)·N r·r
    Rz = sp.resultant(sp.Poly(A, Y), sp.Poly(B, Y)).as_expr()
    Rz = norm_r(red(Rz))
    fz = sp.factor_list(sp.Poly(Rz, Z))[1]
    C = red(S * Nq * RR - P)
    Gs = red(sp.resultant(sp.Poly(A, Y), sp.Poly(C, Y)).as_expr())
    zv = sp.Float(X0[2], 50); sv = sp.Float(X0[3], 50)
    # NS5g, remark 2: not by the size of a float, but by count_roots of every factor on the interval of the box (rational, widened by ±1e-40)
    bx = pickle.load(open(os.path.join(HERE, 'pr3l3_box.pkl'), 'rb'))
    mp.mp.dps = 80
    rq = lambda c, d: sp.Rational(mp.nstr(mp.mpf(c) + d * mp.mpf('1e-40'), 60))
    zlo, zhi = rq(bx[2][0], -1), rq(bx[2][1], 1); slo, shi = rq(bx[3][0], -1), rq(bx[3][1], 1)
    zcnt = [int(ff.count_roots(zlo, zhi)) for ff, _ in fz]
    assert sorted(zcnt) == [0] * (len(fz) - 1) + [1], zcnt
    f = fz[zcnt.index(1)][0]
    CNT['z'] = [(ff.degree(), c) for (ff, _), c in zip(fz, zcnt)]
    H = norm_r(red(sp.resultant(sp.Poly(f.as_expr(), Z), sp.Poly(Gs, Z)).as_expr()))
    hf = sp.factor_list(sp.Poly(H, S))[1]
    scnt = [int(gg.count_roots(slo, shi)) for gg, _ in hf]
    assert sorted(scnt) == [0] * (len(hf) - 1) + [1], scnt
    g = hf[scnt.index(1)][0]
    CNT['s'] = [(gg.degree(), c) for (gg, _), c in zip(hf, scnt)]
    g = sp.Poly(g.as_expr() * sp.sign(g.LC()), S)
    return dict(fz_deg=[ff.degree() for ff, _ in fz], z_poly=str(f.as_expr()), s_poly=g, sec=round(time.time() - t0, 1))


# ---------------------------------------------------------------- intervals (mpmath iv)
def evalp(e, vals, ctx):
    """The polynomial e (x,y,z,s,r) in intervals."""
    P = sp.Poly(e, X, Y, Z, S, RR)
    acc = ctx.mpf(0)
    for mon, c in P.terms():
        t = ctx.mpf(sp.Rational(c).p) / ctx.mpf(sp.Rational(c).q)
        for v, k in zip(vals, mon):
            if k: t = t * v ** k
        acc = acc + t
    return acc


def krawczyk(rad='1e-45'):
    iv = mp.iv; iv.dps = 70
    Gs = system()
    vars_ = (X, Y, Z, S)
    J = [[sp.diff(G, v) for v in vars_] for G in Gs]
    m = [mp.mpf(c) for c in X0]
    # the centre to 70 digits by Newton's method
    mp.mp.dps = 70
    r3 = mp.sqrt(3)
    for _ in range(8):
        Fm = mp.matrix([mp.mpf(sp.N(G.subs({X: m[0], Y: m[1], Z: m[2], S: m[3], RR: r3}), 70)) for G in Gs])
        Jm = mp.matrix([[mp.mpf(sp.N(j.subs({X: m[0], Y: m[1], Z: m[2], S: m[3], RR: r3}), 70)) for j in row] for row in J])
        dx = mp.lu_solve(Jm, Fm)
        m = [m[i] - dx[i] for i in range(4)]
    Ym = mp.inverse(Jm)
    r3i = iv.sqrt(3)
    rad = mp.mpf(rad)
    Xb = [iv.mpf([m[i] - rad, m[i] + rad]) for i in range(4)]
    mi = [iv.mpf(m[i]) for i in range(4)]
    Fm_i = [evalp(G, mi + [r3i], iv) for G in Gs]
    JX = [[evalp(j, Xb + [r3i], iv) for j in row] for row in J]
    K = []
    for i in range(4):
        acc = mi[i]
        for j in range(4):
            acc = acc - iv.mpf(Ym[i, j]) * Fm_i[j]
        for j in range(4):
            cij = (iv.mpf(1) if i == j else iv.mpf(0))
            for k in range(4):
                cij = cij - iv.mpf(Ym[i, k]) * JX[k][j]
            acc = acc + cij * (Xb[j] - mi[j])
        K.append(acc)
    inside = all(LO(Xb[i]) < LO(K[i]) and HI(K[i]) < HI(Xb[i]) for i in range(4))
    return dict(inside=inside, box=Xb, K=K, mid=m)


def piece_iv(ctx):
    """The same values as VS and FACES in ctx (mp.iv). r = sqrt3 is ctx.sqrt(3)."""
    r3 = ctx.sqrt(3)
    def cv(e):
        e = sp.sympify(e)
        P = sp.Poly(e * RR, RR)          # every component has the form (c0 + c1 r + c2 r^2)/r (powers of r from -1 to 1)
        acc = ctx.mpf(0)
        for (k,), c in P.terms():
            c = sp.Rational(c)
            acc = acc + ctx.mpf(c.p) / c.q * r3 ** k
        return acc / r3
    V = [[cv(c) for c in v] for v in VS]
    F = [([cv(c) for c in a], cv(b)) for a, b in FACES]
    return V, F


def upper_check(box):
    """The configuration at s* itself: A = R*P - c, B = -A. Checks in intervals that the chosen vertices are the maximum and minimum along each axis (away from the other vertices),
    that w_y < s*, and the orientation of facet 4 (if a_y > 0, the corner with sigma_y = +1 is the maximum of g). The equalities (widths x, z = s*, corner on the facet) are G = 0."""
    iv = mp.iv; iv.dps = 70
    x, y, z, s = box
    one = iv.mpf(1)
    Nq = one + x * x + y * y + z * z
    M = [[one + x * x - y * y - z * z, 2 * (x * y - z), 2 * (x * z + y)],
         [2 * (x * y + z), one - x * x + y * y - z * z, 2 * (y * z - x)],
         [2 * (x * z - y), 2 * (y * z + x), one - x * x - y * y + z * z]]
    V, F = piece_iv(iv)
    W = [[sum((M[i][j] * v[j] for j in range(3)), iv.mpf(0)) / Nq for i in range(3)] for v in V]
    sel = {0: (4, [1]), 1: (5, [2]), 2: (0, [3, 5])}   # axis: (maximum, vertices of the minimum)
    rep = {}
    for i, (vt, vb) in sel.items():
        for v in range(6):
            if v != vt: assert HI(W[v][i]) < LO(W[vt][i]), ('maximum', i, v)
            if v not in vb: assert LO(W[v][i]) > HI(W[vb[0]][i]), ('minimum', i, v)
        rep[i] = (W[vt][i] - W[vb[0]][i])
    assert HI(rep[1]) < LO(s), 'w_y < s*'
    a4 = [sum((M[i][j] * F[KF][0][j] for j in range(3)), iv.mpf(0)) / Nq for i in range(3)]
    # the corner where g of facet 4 is maximal is sigma_i = sign(a_i). If it is +1 along y, it is the corner of p_y in G4
    assert LO(a4[1]) > 0
    # the other facets are negative at that corner (and on the whole box): g_k = a_k·cen + Sum|a_ki| h_i - b_k < 0
    cen = [(W[sel[i][0]][i] + W[sel[i][1][0]][i]) / 2 for i in range(3)]
    h = [(s - rep[i]) / 2 for i in range(3)]
    gk = []
    for k, (a, b) in enumerate(F):
        ak = [sum((M[i][j] * a[j] for j in range(3)), iv.mpf(0)) / Nq for i in range(3)]
        g = sum((ak[i] * cen[i] + abs(ak[i]) * iv.mpf([0, max(HI(h[i]), 0)]) for i in range(3)), iv.mpf(0)) - b
        gk.append((k, mp.nstr(LO(g), 8), mp.nstr(HI(g), 8)))
        if k != KF: assert HI(g) < 0, ('facet', k)
    return dict(widths=[mp.nstr(rep[i].mid, 20) for i in range(3)], a4=[mp.nstr(c.mid, 10) for c in a4], g=gk)


def cmd_exact():
    out = dict(step='exact', when=time.strftime('%Y-%m-%d %H:%M'))
    el = eliminate()
    g = el['s_poly']
    out['s_poly'] = str(g.as_expr()); out['z_factor_degs'] = el['fz_deg']; out['elim_sec'] = el['sec']
    assert tuple(g.all_coeffs()) == POLY16, g
    assert g.is_irreducible
    kr = krawczyk()
    out['krawczyk_inside'] = kr['inside']
    assert kr['inside']
    sbox = kr['box'][3]
    out['s_box'] = [mp.nstr(LO(sbox), 55), mp.nstr(HI(sbox), 55)]
    # s* is the only real root there: the polynomial has exactly 1 real root in a rational interval [lo, hi] that contains the box
    lo = sp.Rational(mp.nstr(LO(sbox) - mp.mpf('1e-40'), 60)); hi = sp.Rational(mp.nstr(HI(sbox) + mp.mpf('1e-40'), 60))
    out['roots_in_box'] = int(g.count_roots(lo, hi))
    assert out['roots_in_box'] == 1
    out['real_roots'] = [str(sp.N(rt, 20)) for rt in sp.Poly(g).real_roots()]
    out['upper'] = upper_check(kr['box'])
    out['q_star'] = [mp.nstr(c.mid, 40) for c in kr['box'][:3]]
    pickle.dump([(mp.nstr(LO(c), 75), mp.nstr(HI(c), 75)) for c in kr['box']], open(os.path.join(HERE, 'pr3l3_box.pkl'), 'wb'))
    return out


# ---------------------------------------------------------------- neighbourhood (check_boxes of local_iv as it is)
def load_box():
    b = pickle.load(open(os.path.join(HERE, 'pr3l3_box.pkl'), 'rb'))
    return [mp.iv.mpf([lo, hi]) for lo, hi in b]


def make_build(box):
    import local_iv as LI
    from local_iv import Poly, qmul, Mq

    def build(key, kth, kind):
        assert kind == 'point'
        iv = mp.iv
        nv = 3
        xs, ys, zs, s_iv = box
        V_iv, F_iv = piece_iv(iv)
        A_iv = [(a, b) for a, b in F_iv]
        one, zero = Poly.const(1, nv), Poly.const(0, nv)
        qs = (one, Poly.const(xs, nv), Poly.const(ys, nv), Poly.const(zs, nv))
        u = [Poly.var(j, nv) for j in range(3)]
        q = qmul(qs, (one, u[0], u[1], u[2]))
        M = Mq(q)
        N = q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]
        W = [[sum((M[i][j] * v[j] for j in range(3)), zero) for i in range(3)] for v in V_iv]
        An = [[sum((M[i][j] * a[j] for j in range(3)), zero) for i in range(3)] for a, _ in A_iv]
        # values at R* (float)
        x0, y0, z0 = (float(c.mid) for c in (xs, ys, zs))
        Rf = np.array(sp.Matrix(Msym(x0, y0, z0)).tolist(), float) / (1 + x0 * x0 + y0 * y0 + z0 * z0)
        Vf = np.array([[float(c.mid) for c in v] for v in V_iv]); RV = Vf @ Rf.T
        sf = float(s_iv.mid)
        pieces_w = [W[4][0] - W[1][0] - N * s_iv, W[0][2] - W[3][2] - N * s_iv, W[0][2] - W[5][2] - N * s_iv]
        pieces_f, inactive = [], []
        for k, (a, b) in enumerate(A_iv):
            af = Rf @ np.array([float(c.mid) for c in a])
            gk = sum(abs(af[i]) * sf / 2 + min(af[i] * RV[v][i] for v in range(6)) for i in range(3)) - float(b.mid)
            if k != KF:
                assert gk < -1e-6, ('another facet is active', k, gk)
                inactive.append(k); continue
            assert abs(gk) < 1e-12 and min(abs(af)) > 1e-3
            sg = [1 if af[i] > 0 else -1 for i in range(3)]
            mins = {0: {1: [1], -1: [4]}, 1: {1: [2], -1: [5]}, 2: {1: [3, 5], -1: [0]}}
            choices = []
            import itertools
            for vsel in itertools.product(*[mins[i][sg[i]] for i in range(3)]):
                P = zero
                for i in range(3):
                    P = P + An[k][i] * (N * (s_iv * sg[i] / 2) + W[vsel[i]][i])
                P = P - N * N * b
                choices.append((P, None))
            pieces_f.append(dict(k=k, branches=[choices], signs=[(i, sg[i]) for i in range(3)]))
        for P in pieces_w + [c[0] for f in pieces_f for br in f['branches'] for c in br]:
            c = P.d.get((0, 0, 0), iv.mpf(0))
            assert 0 in c, ('the constant term does not contain 0', c)
        return dict(M=M, N=N, V_iv=V_iv, A_iv=A_iv, s_iv=s_iv, An=An), pieces_w, pieces_f, inactive

    LI.build = build
    return LI


def cmd_local(rho0, maxbox=3_000_000):
    mp.iv.dps = 40          # NS5g, remark 1: set the precision to 40 digits before reading the box
    box = load_box()
    assert max(float(c.delta) for c in box) < 1e-40, [float(c.delta) for c in box]
    LI = make_build(box)
    r = LI.verify('pr3l3', None, 'point', rho0, 1.0, maxbox)
    r['step'] = 'local'; r['when'] = time.strftime('%Y-%m-%d %H:%M')
    return r


# ---------------------------------------------------------------- outside the neighbourhood (copy of outer_iv.run, Rs from q*)
def cmd_outer(rho0, maxbox=30_000_000, width0=0.41422, batch=20000):
    import centre_iv_ns5f as C
    from outer_iv import cube_group, piece_group
    from scipy.spatial.transform import Rotation as Rot
    box = load_box()
    s0 = C.up(C.up(float(HI(box[3]))))
    x0, y0, z0 = (float(c.mid) for c in box[:3])
    Rs = np.array(sp.Matrix(Msym(x0, y0, z0)).tolist(), float) / (1 + x0 * x0 + y0 * y0 + z0 * z0)
    Vf, VI = C.solid('pr3l3')
    A, Bv = C.faces(Vf, VI)
    cg = cube_group(); pg = piece_group(Vf)
    pairs = [(g, h) if np.linalg.det(g) > 0 else (-g, -h) for g in cg for h in pg if np.linalg.det(g) * np.linalg.det(h) > 0]
    ang = 2 * np.arctan(0.999 * rho0)
    Q = []
    for g, h in pairs:
        qq = Rot.from_matrix(g @ Rs @ h).as_quat()
        Q.append([qq[3], qq[0], qq[1], qq[2]])
    Q = np.unique(np.round(np.array(Q) * np.sign(np.array(Q)[:, :1] + 1e-15), 12), axis=0)
    c2 = np.cos(ang / 2) ** 2
    m = 8
    gg = np.linspace(-width0, width0, m + 1)
    lo = np.array([[gg[a], gg[b], gg[c]] for a in range(m) for b in range(m) for c in range(m)])
    hi = lo + (gg[1] - gg[0])
    stack = [(lo, hi)]
    nbox = nexcl = 0; t0 = time.time()
    res = None
    while stack:
        a, b = stack.pop()
        if len(a) > batch:
            stack.append((a[batch:], b[batch:])); a, b = a[:batch], b[:batch]
        l1 = np.where(a > 0, a, np.where(b < 0, -b, 0.0)).sum(1)
        keep = l1 <= 1.0
        a, b = a[keep], b[keep]
        if len(a) == 0: continue
        dlo = np.repeat(Q[None, :, 0].copy(), len(a), 0); dhi = dlo.copy()
        for j in range(3):
            p1 = a[:, j:j + 1] * Q[None, :, j + 1]; p2 = b[:, j:j + 1] * Q[None, :, j + 1]
            dlo += np.minimum(p1, p2); dhi += np.maximum(p1, p2)
        dabs = np.maximum(np.maximum(dlo, -dhi), 0.0) * (1 - 1e-12)
        Nhi = (1 + (np.maximum(a ** 2, b ** 2)).sum(1)) * (1 + 1e-12)
        ex = ((dabs ** 2) > c2 * Nhi[:, None]).any(1)
        nexcl += int(ex.sum())
        a, b = a[~ex], b[~ex]
        if len(a) == 0: continue
        acc = C.check(Vf, VI, A, Bv, s0, a, b)
        nbox += len(a)
        a, b = a[~acc], b[~acc]
        if len(a) == 0: continue
        wd = b - a
        if wd.max() < 1e-9:
            res = dict(ok=False, why='boxes became too small', where=a[:3].tolist()); break
        k = wd.argmax(1); ix = np.arange(len(a))
        mid = (a[ix, k] + b[ix, k]) / 2
        b1 = b.copy(); b1[ix, k] = mid
        a2 = a.copy(); a2[ix, k] = mid
        stack.append((np.concatenate([a, a2]), np.concatenate([b1, b])))
        if nbox > maxbox:
            res = dict(ok=False, why='box limit', where=a[:2].tolist()); break
    if res is None: res = dict(ok=True)
    res.update(step='outer', key='pr3l3', rho0=rho0, s0=s0, nbox=nbox, nexcl=nexcl, n_images=len(Q),
               sec=round(time.time() - t0, 1), when=time.strftime('%Y-%m-%d %H:%M'))
    return res


def rat(v):
    """mp.mpf (a finite binary fraction) -> string 'numerator/denominator' of the exact rational."""
    sg, m, e, _ = mp.mpf(v)._mpf_
    m = -int(m) if sg else int(m)
    return '%d/%d' % (m * 2 ** e, 1) if e >= 0 else '%d/%d' % (m, 2 ** (-e))


def cmd_kint():
    kr = krawczyk()
    ex = ['x', 'y', 'z', 's']
    out = dict(step='kint', when=time.strftime('%Y-%m-%d %H:%M'), inside=bool(kr['inside']), rad='1e-45', dps=70,
               mid=[mp.nstr(c, 60) for c in kr['mid']])
    out['box'] = {n: dict(lo=rat(LO(c)), hi=rat(HI(c)), lo_dec=mp.nstr(LO(c), 60), hi_dec=mp.nstr(HI(c), 60)) for n, c in zip(ex, kr['box'])}
    out['K'] = {n: dict(lo=rat(LO(c)), hi=rat(HI(c)), lo_dec=mp.nstr(LO(c), 60), hi_dec=mp.nstr(HI(c), 60)) for n, c in zip(ex, kr['K'])}
    out['strict_inside'] = {n: bool(LO(b) < LO(k) and HI(k) < HI(b)) for n, b, k in zip(ex, kr['box'], kr['K'])}
    out['ratio_K_width_over_box_width'] = {n: mp.nstr((HI(k) - LO(k)) / (HI(b) - LO(b)), 8) for n, b, k in zip(ex, kr['box'], kr['K'])}
    return out


def cmd_roots():
    import subprocess
    rc = os.path.join(HERE, 'roots_check.py')
    t0 = time.time()
    cp = subprocess.run([sys.executable, '-X', 'utf8', rc], capture_output=True, text=True, encoding='utf-8')
    lines = [l for l in cp.stdout.splitlines() if l.strip()]
    z = [int(l.rsplit(' ', 1)[1]) for l in lines if l.startswith('zfac')]
    sf = [int(l.rsplit(' ', 1)[1]) for l in lines if l.startswith('sfac')]
    above = [int(l.split("above s-int")[1]) for l in lines if 'above s-int' in l]
    tot = [int(l.split('total')[1].split()[0]) for l in lines if l.startswith('g real roots')]
    return dict(step='roots_check', when=time.strftime('%Y-%m-%d %H:%M'), returncode=cp.returncode, z_counts=z, s_counts=sf,
                real_roots_total=tot, roots_above_s_int=above, stdout=lines, stderr=cp.stderr[-500:], sec=round(time.time() - t0, 1))


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'factors':
        el = eliminate(); g = el['s_poly']
        assert tuple(g.all_coeffs()) == POLY16 and g.is_irreducible
        r = dict(step='factors', when=time.strftime('%Y-%m-%d %H:%M'), z_factors=CNT['z'], s_factors=CNT['s'], elim_sec=el['sec'], s_poly_is_POLY16=True)
    elif cmd == 'kint': r = cmd_kint()
    elif cmd == 'roots': r = cmd_roots()
    elif cmd == 'exact': raise SystemExit('exact writes the pkl, so it is not used in this copy')
    elif cmd == 'local': r = cmd_local(float(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 3_000_000)
    elif cmd == 'outer': r = cmd_outer(float(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 30_000_000)
    else: raise SystemExit(cmd)
    line = json.dumps(r, ensure_ascii=False, default=str)
    print(line, flush=True)
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line + '\n')
