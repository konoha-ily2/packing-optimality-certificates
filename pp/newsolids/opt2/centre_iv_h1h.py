"""NS5 stage 0: interval check of the centre lemma (cube container, lower bound for n=2).

Lemma: let the cube have side s and centre at the origin. If, for every rotation R and translation t that put the piece P into it, the origin lies in the interior of the piece, then
two pieces cannot be placed with disjoint interiors. For fixed R the admissible t form a box, axis by axis, and the box of -t is
  cen(R) + Prod_i [-h_i, h_i], cen_i = (max_i + min_i)/2, h_i = (s - w_i)/2 (w_i is the width of RP along axis i).
RP is convex, so the box lies in int RP <=> for each facet k
  g_k(R,s) = a_k(R)·cen + Sum_i |a_k(R)_i| h_i - b_k < 0.
Acceptance at s0: for each box of rotations, "lower bound(max_i w_i) > s0 (cannot be placed)" or "upper bound(g_k) < 0 for all k".
Only those R that can be placed matter, so h_i is intersected with [0, inf).

Rotations: quaternion q = (1,x,y,z), R = M(q)/|q|^2. We cover the Rodrigues fundamental domain of the rotation group of the cube (24),
|x|,|y|,|z| <= sqrt2-1, |x|+|y|+|z| <= 1 (widened outwards to ±0.41422).
The intervals are on floats; every operation is widened outwards by 1 ulp with nextafter (IEEE rounds to nearest, error <= 0.5 ulp).
The vertices are intervals rounded outwards from mpmath (50 digits). The facets are the combinatorics of scipy's convex hull, the normals are interval cross products.

Usage: python -X utf8 centre_iv.py NAME s0 [maximal number of boxes]
NAME: pr{n}[l{L}], ap{n} (edge 1, prL has height L)."""
import sys, time
import numpy as np
import mpmath as mp
from scipy.spatial import ConvexHull

mp.mp.dps = 50
INF = np.inf
dn = lambda a: np.nextafter(a, -INF)
up = lambda a: np.nextafter(a, INF)


class I:
    __slots__ = ('lo', 'hi')

    def __init__(s, lo, hi=None):
        s.lo = np.asarray(lo, float)
        s.hi = s.lo if hi is None else np.asarray(hi, float)

    def __add__(a, b):
        b = b if isinstance(b, I) else I(b)
        return I(dn(a.lo + b.lo), up(a.hi + b.hi))
    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-(b if isinstance(b, I) else I(b)))

    def __rsub__(a, b):
        return (-a) + b

    def __mul__(a, b):
        b = b if isinstance(b, I) else I(b)
        p = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]
        return I(dn(np.minimum.reduce(p)), up(np.maximum.reduce(p)))
    __rmul__ = __mul__

    def sq(a):
        lo2, hi2 = a.lo * a.lo, a.hi * a.hi
        m = np.maximum(lo2, hi2)
        z = (a.lo <= 0) & (a.hi >= 0)
        mn = np.where(z, 0.0, np.minimum(lo2, hi2))
        return I(np.where(z, 0.0, dn(mn)), up(m))

    def abs(a):
        z = (a.lo <= 0) & (a.hi >= 0)
        lo = np.where(z, 0.0, np.minimum(np.abs(a.lo), np.abs(a.hi)))
        return I(lo, np.maximum(np.abs(a.lo), np.abs(a.hi)))

    def recip_pos(a):  # a > 0
        return I(dn(1.0 / a.hi), up(1.0 / a.lo))

    def __getitem__(a, k):
        return I(a.lo[k], a.hi[k])


def solid(name):
    """Intervals for the vertices (rounded outwards from mpmath) and the float vertices."""
    if name.startswith('pr'):
        rest = name[2:]
        n, L = (rest.split('l') + ['1'])[:2]
        n = int(n); L = mp.mpf(L.replace('15', '1.5')) if L != '1' else mp.mpf(1)
        r = 1 / (2 * mp.sin(mp.pi / n))
        V = [(r * mp.cos(2 * mp.pi * k / n), r * mp.sin(2 * mp.pi * k / n), z)
             for k in range(n) for z in (L / 2, -L / 2)]
    elif name.startswith('ap'):
        n = int(name[2:])
        r = 1 / (2 * mp.sin(mp.pi / n))
        h = mp.sqrt(1 - 2 * r * r * (1 - mp.cos(mp.pi / n)))
        V = [(r * mp.cos(2 * mp.pi * k / n), r * mp.sin(2 * mp.pi * k / n), h / 2) for k in range(n)]
        V += [(r * mp.cos(2 * mp.pi * (k + mp.mpf(1) / 2) / n), r * mp.sin(2 * mp.pi * (k + mp.mpf(1) / 2) / n), -h / 2)
              for k in range(n)]
    else:
        raise SystemExit('name ' + name)
    Vf = np.array([[float(c) for c in v] for v in V])
    lo = np.array([[float(mp.mpf(c) - abs(c) * mp.mpf(2) ** -60 - mp.mpf(2) ** -150) for c in v] for v in V])
    hi = np.array([[float(mp.mpf(c) + abs(c) * mp.mpf(2) ** -60 + mp.mpf(2) ** -150) for c in v] for v in V])
    lo, hi = dn(lo), up(hi)   # margin: relative 2^-60 plus absolute 2^-150 (coordinates whose true value is 0, CH1f). Rounding to float is also outwards
    return Vf, I(lo, hi)


def faces(Vf, VI):
    """For each facet (interval for the normal a, interval for b). The triangles of the convex hull are grouped by plane."""
    h = ConvexHull(Vf)
    planes = {}
    for simp, eq in zip(h.simplices, h.equations):
        key = tuple(np.round(eq, 9))
        if key not in planes:
            planes[key] = simp
    A_lo, A_hi, B_lo, B_hi = [], [], [], []
    for key, (i, j, k) in planes.items():
        e1 = VI[j] - VI[i]; e2 = VI[k] - VI[i]
        ax = e1[1] * e2[2] - e1[2] * e2[1]
        ay = e1[2] * e2[0] - e1[0] * e2[2]
        az = e1[0] * e2[1] - e1[1] * e2[0]
        nf = np.cross(Vf[j] - Vf[i], Vf[k] - Vf[i])
        sg = 1.0 if nf @ np.array(key[:3]) > 0 else -1.0
        a = [ax * sg, ay * sg, az * sg]
        b = a[0] * VI[i][0] + a[1] * VI[i][1] + a[2] * VI[i][2]
        A_lo.append([c.lo for c in a]); A_hi.append([c.hi for c in a])
        B_lo.append(b.lo); B_hi.append(b.hi)
    return I(np.array(A_lo), np.array(A_hi)), I(np.array(B_lo), np.array(B_hi))


def check_faces(Vf, VI, A, Bv):
    """Check of the list of facets (remark 2 of CH1r): each edge is shared by exactly two facets, each facet carries at least 3 vertices,
    and the vertices off the facet satisfy a·v - b < 0 (strictly) in intervals. An assert fails otherwise."""
    import itertools
    h = ConvexHull(Vf)
    nf = A.lo.shape[0]
    pl = {}
    for simp, eq in zip(h.simplices, h.equations):
        pl.setdefault(tuple(np.round(eq, 9)), []).append(simp)
    edges = {}
    for sl in pl.values():
        es = set()
        for s in sl:
            for e in itertools.combinations(sorted(s), 2):
                es.add(e)
        # diagonals inside a facet (edges shared by two triangles of the same facet) are not counted
        cnt = {}
        for s in sl:
            for e in itertools.combinations(sorted(s), 2):
                cnt[e] = cnt.get(e, 0) + 1
        for e, c in cnt.items():
            if c == 1:
                edges[e] = edges.get(e, 0) + 1
    assert len(pl) == nf and all(c == 2 for c in edges.values()), ('edge sharing', len(pl), nf, set(edges.values()))
    for k in range(nf):
        g = -I(Bv.lo[k], Bv.hi[k])
        for j in range(3):
            g = g + I(A.lo[k, j], A.hi[k, j]) * I(VI.lo[:, j], VI.hi[:, j])
        on = (g.lo <= 0) & (g.hi >= 0)
        assert on.sum() >= 3 and (g.hi[~on] < 0).all(), ('a vertex off the facet is not strictly inside', k)


def rot_iv(xlo, xhi):
    """Boxes (B,3) -> intervals for R (B,3,3). q=(1,x,y,z), R = M/|q|^2."""
    x, y, z = I(xlo[:, 0], xhi[:, 0]), I(xlo[:, 1], xhi[:, 1]), I(xlo[:, 2], xhi[:, 2])
    xx, yy, zz = x.sq(), y.sq(), z.sq()
    N = 1.0 + xx + yy + zz
    iN = N.recip_pos()
    xy, xz, yz = x * y, x * z, y * z
    M = [[1.0 + xx - yy - zz, 2.0 * (xy - z), 2.0 * (xz + y)],
         [2.0 * (xy + z), 1.0 - xx + yy - zz, 2.0 * (yz - x)],
         [2.0 * (xz - y), 2.0 * (yz + x), 1.0 - xx - yy + zz]]
    R = [[(M[i][j] if isinstance(M[i][j], I) else I(M[i][j])) * iN for j in range(3)] for i in range(3)]
    # each entry lies in [-1,1]
    return [[I(np.maximum(R[i][j].lo, -1.0), np.minimum(R[i][j].hi, 1.0)) for j in range(3)] for i in range(3)]


def check(Vf, VI, A, Bv, s0, xlo, xhi):
    """For each box: accepted (True) / undecided (False)."""
    R = rot_iv(xlo, xhi)
    B = xlo.shape[0]
    # rotated vertices W_vi = Sum_j R_ij V_vj   (B, nv), axis by axis
    mx, mn = [], []
    for i in range(3):
        acc = None
        for j in range(3):
            t = R[i][j][:, None] * I(VI.lo[None, :, j], VI.hi[None, :, j])
            acc = t if acc is None else acc + t
        mx.append(I(acc.lo.max(1), acc.hi.max(1)))
        mn.append(I(acc.lo.min(1), acc.hi.min(1)))
    w = [mx[i] - mn[i] for i in range(3)]
    wmax_lo = np.maximum.reduce([wi.lo for wi in w])
    done = wmax_lo > s0
    cen = [(mx[i] + mn[i]) * 0.5 for i in range(3)]
    hh = [(s0 - w[i]) * 0.5 for i in range(3)]
    hh = [I(np.maximum(h.lo, 0.0), np.maximum(h.hi, 0.0)) for h in hh]
    ok = np.ones(B, bool)
    nf = A.lo.shape[0]
    for k in range(nf):
        g = -I(Bv.lo[k], Bv.hi[k])
        for i in range(3):
            ak = None
            for j in range(3):
                t = R[i][j] * I(A.lo[k, j], A.hi[k, j])
                ak = t if ak is None else ak + t
            g = g + ak * cen[i] + ak.abs() * hh[i]
        ok &= g.hi < 0
    return done | ok


def run(name, s0, maxbox=5_000_000, width0=0.41422, batch=20000, log=True):
    Vf, VI = solid(name)
    A, Bv = faces(Vf, VI)
    # initial boxes: [-w0,w0]^3 cut into 8^3
    m = 8
    g = np.linspace(-width0, width0, m + 1)
    lo = np.array([[g[a], g[b], g[c]] for a in range(m) for b in range(m) for c in range(m)])
    hi = np.array([[g[a + 1], g[b + 1], g[c + 1]] for a in range(m) for b in range(m) for c in range(m)])   # CH1h: the same value as lo of the neighbouring box (closes the gap of 1 ulp)
    stack = [(lo, hi)]   # LIFO. Memory is about depth × batch
    nbox = 0; minw = INF; t0 = time.time()
    while stack:
        a, b = stack.pop()
        if len(a) > batch:
            stack.append((a[batch:], b[batch:])); a, b = a[:batch], b[:batch]
        # drop what is outside the fundamental domain (lower bound of |x|+|y|+|z| > 1)
        l1 = np.where(a > 0, a, np.where(b < 0, -b, 0.0)).sum(1)
        keep = l1 <= 1.0
        a, b = a[keep], b[keep]
        if len(a) == 0:
            continue
        acc = check(Vf, VI, A, Bv, s0, a, b)
        nbox += len(a)
        a, b = a[~acc], b[~acc]
        if len(a) == 0:
            continue
        wd = b - a
        if wd.max() < 1e-9:
            return dict(ok=False, nbox=nbox, why='boxes became too small', where=a[:3])
        minw = min(minw, wd.max(1).min())
        k = wd.argmax(1); ix = np.arange(len(a))
        mid = (a[ix, k] + b[ix, k]) / 2
        b1 = b.copy(); b1[ix, k] = mid
        a2 = a.copy(); a2[ix, k] = mid
        stack.append((np.concatenate([a, a2]), np.concatenate([b1, b])))
        if nbox > maxbox:
            return dict(ok=False, nbox=nbox, why='box limit', left=sum(len(x[0]) for x in stack))
    return dict(ok=True, nbox=nbox, minw=minw, sec=time.time() - t0)


if __name__ == '__main__':
    name, s0 = sys.argv[1], float(sys.argv[2])
    mb = int(sys.argv[3]) if len(sys.argv) > 3 else 5_000_000
    t0 = time.time()
    r = run(name, s0, mb)
    print(name, s0, r, f'{time.time() - t0:.1f}s', flush=True)
