"""NS5 stage 0: interval check outside the neighbourhood (at s0 = s* itself; centre_iv with the removal of the neighbourhood added). 12/02.

As in centre_iv.run, the Rodrigues fundamental domain of the rotation group of the cube is covered by boxes, and a box is accepted if
"lower bound(w_max) > s0" or "upper bound(g_k) < 0 for all facets". s0 is an upper bound of s* in float (g and the width condition are both
monotone in s0, so acceptance at s0 >= s* also holds for s < s*).
In addition the following boxes are removed without being accepted (they are checked by local_iv.py):
  point type: boxes on which the angle of the rotation from one of the images g_c R* g_p of R* (g_c in the 48 symmetries of the cube, g_p in the symmetries of the piece, reflections in pairs: product of det = +1)
          is at most 2·atan(0.999·rho0) (decided by a lower bound of the inner product of quaternions). The set |u|_inf <= rho0 of local_iv
          contains all rotations with |u|_2 <= rho0, that is, with angle at most 2·atan(rho0).
  tube type: write R h^-1 = g R* Rz(tau) S for an image (S is the tilt, about a horizontal axis); boxes on which the angle of the tilt is <= 2·atan(0.999·rho0)
          and |tan(tau/2)| <= 0.999·zw throughout (p = conj(q_g q*) ⊗ q ⊗ conj(q_h) is linear in q,
          turn = (p_w, 0, 0, p_z), cos^2(tilt/2) = (p_w^2 + p_z^2)/|p|^2). This is the same splitting as the tube (z, u1, u2) of local_iv.
Usage: python -X utf8 outer_iv.py CASE THETA_INDEX TYPE(point|tube) rho0 [zw (tube) [maximal number of boxes]]"""
import sys, time, json
import numpy as np
import sympy as sp
from scipy.spatial.transform import Rotation as Rot
import centre_iv_h1h as C
import exact_upper as EU


def cube_group():
    out = []
    import itertools
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            M = np.zeros((3, 3))
            for i in range(3): M[i, p[i]] = sg[i]
            out.append(M)                    # 48, with the reflections
    return out


def piece_group(Vf):
    n = len(Vf)
    out = []
    key = lambda W: set(map(tuple, np.round(W, 9)))
    base = key(Vf)
    m = 720                                  # steps of 0.5 degrees (contains all 2 pi/n and pi/n)
    for j in range(m):
        t = 2 * np.pi * j / m
        Rz = np.array([[np.cos(t), -np.sin(t), 0], [np.sin(t), np.cos(t), 0], [0, 0, 1]])
        for H in (np.eye(3), np.diag([1.0, -1.0, -1.0]), np.diag([1.0, 1.0, -1.0]), np.diag([1.0, -1.0, 1.0])):
            G = Rz @ H
            if key(Vf @ G.T) == base: out.append(G)
    return out


def Lmat(a):
    w, x, y, z = a
    return np.array([[w, -x, -y, -z], [x, w, -z, y], [y, z, w, -x], [z, -y, x, w]])


def Rmat(b):
    w, x, y, z = b
    return np.array([[w, -x, -y, -z], [x, w, z, -y], [y, -z, w, x], [z, y, -x, w]])


def wxyz(M):
    q = Rot.from_matrix(M).as_quat()
    return np.array([q[3], q[0], q[1], q[2]])


def conj(q): return q * np.array([1, -1, -1, -1])


def run(key, kth, kind, rho0, zw=None, maxbox=30_000_000, width0=0.41422, batch=20000):
    r = EU.run(key)
    sstar = sp.sympify(r['s_star'])
    s0 = C.up(float(sp.N(sstar, 30)))
    s0 = C.up(s0)
    name = key
    Vf, VI = C.solid(name)
    A, Bv = C.faces(Vf, VI)
    cth = np.cos(np.pi * kth / 720); sth = np.sin(np.pi * kth / 720)
    Rs = np.array([[cth, -sth, 0], [sth, cth, 0], [0, 0, 1.0]])
    cg = cube_group(); pg = piece_group(Vf)
    # the images are g R* h (det g · det h = +1). A pair of reflections is replaced by -g, -h (both are rotations).
    pairs = [(g, h) if np.linalg.det(g) > 0 else (-g, -h) for g in cg for h in pg
             if np.linalg.det(g) * np.linalg.det(h) > 0]
    ang = 2 * np.arctan(0.999 * rho0)
    if kind == 'point':
        Q = []
        for g, h in pairs:
            q = Rot.from_matrix(g @ Rs @ h).as_quat()   # (x,y,z,w)
            Q.append([q[3], q[0], q[1], q[2]])
        Q = np.unique(np.round(np.array(Q) * np.sign(np.array(Q)[:, :1] + 1e-15), 12), axis=0)
        c2 = np.cos(ang / 2) ** 2
    else:
        # tube: R h^-1 = g R* Rz(tau) S, p = conj(q_g q*) ⊗ q ⊗ conj(q_h); turn |p_z/p_w| <= 0.999 zw, tilt <= ang
        Ps = []
        for g, h in pairs:
            Ps.append(Lmat(conj(wxyz(g @ Rs))) @ Rmat(conj(wxyz(h))))
        Ps = np.unique(np.round(np.array(Ps), 12), axis=0)
        c2 = np.cos(ang / 2) ** 2; zt = 0.999 * zw
    m = 8
    g = np.linspace(-width0, width0, m + 1)
    lo = np.array([[g[a], g[b], g[c]] for a in range(m) for b in range(m) for c in range(m)])
    hi = np.array([[g[a + 1], g[b + 1], g[c + 1]] for a in range(m) for b in range(m) for c in range(m)])   # CH1h: the same value as lo of the neighbouring box (closes the gap of 1 ulp)
    stack = [(lo, hi)]
    nbox = nexcl = 0; t0 = time.time()
    while stack:
        a, b = stack.pop()
        if len(a) > batch:
            stack.append((a[batch:], b[batch:])); a, b = a[:batch], b[:batch]
        l1 = np.where(a > 0, a, np.where(b < 0, -b, 0.0)).sum(1)
        keep = l1 <= 1.0
        a, b = a[keep], b[keep]
        if len(a) == 0: continue
        # boxes to remove
        if kind == 'point':
            # d = w' + x x' + y y' + z z' (q = (1,x,y,z))
            dlo = Q[None, :, 0].copy(); dhi = Q[None, :, 0].copy()
            dlo = np.repeat(dlo, len(a), 0); dhi = np.repeat(dhi, len(a), 0)
            for j in range(3):
                p1 = a[:, j:j + 1] * Q[None, :, j + 1]; p2 = b[:, j:j + 1] * Q[None, :, j + 1]
                dlo += np.minimum(p1, p2); dhi += np.maximum(p1, p2)
            dabs = np.maximum(np.maximum(dlo, -dhi), 0.0) * (1 - 1e-12)
            Nhi = (1 + (np.maximum(a ** 2, b ** 2)).sum(1)) * (1 + 1e-12)
            ex = ((dabs ** 2) > c2 * Nhi[:, None]).any(1)
        else:
            ex = np.zeros(len(a), bool)
            for Pm in Ps:
                comp = []
                for r in range(4):
                    lo_ = np.full(len(a), Pm[r, 0]); hi_ = lo_.copy()
                    for j in range(3):
                        p1 = a[:, j] * Pm[r, j + 1]; p2 = b[:, j] * Pm[r, j + 1]
                        lo_ = lo_ + np.minimum(p1, p2); hi_ = hi_ + np.maximum(p1, p2)
                    comp.append((lo_, hi_))
                sq_lo = [np.where(l > 0, l * l, np.where(h < 0, h * h, 0.0)) for l, h in comp]
                sq_hi = [np.maximum(l * l, h * h) for l, h in comp]
                abs_lo = [np.where(l > 0, l, np.where(h < 0, -h, 0.0)) for l, h in comp]
                abs_hi = [np.maximum(-l, h) for l, h in comp]
                A_ = (sq_lo[0] + sq_lo[3]) * (1 - 1e-12); B_ = (sq_hi[1] + sq_hi[2]) * (1 + 1e-12)
                ex |= (A_ * (1 - c2) > c2 * B_) & (abs_hi[3] * (1 + 1e-12) < zt * abs_lo[0])
        nexcl += int(ex.sum())
        a, b = a[~ex], b[~ex]
        if len(a) == 0: continue
        acc = C.check(Vf, VI, A, Bv, s0, a, b)
        nbox += len(a)
        a, b = a[~acc], b[~acc]
        if len(a) == 0: continue
        wd = b - a
        if wd.max() < 1e-9:
            return dict(key=key, ok=False, nbox=nbox, why='boxes became too small', where=a[:3].tolist())
        k = wd.argmax(1); ix = np.arange(len(a))
        mid = (a[ix, k] + b[ix, k]) / 2
        b1 = b.copy(); b1[ix, k] = mid
        a2 = a.copy(); a2[ix, k] = mid
        stack.append((np.concatenate([a, a2]), np.concatenate([b1, b])))
        if nbox > maxbox:
            return dict(key=key, ok=False, nbox=nbox, why='box limit', where=a[:2].tolist())
    return dict(key=key, kind=kind, kth=kth, rho0=rho0, s0=s0, ok=True, nbox=nbox, nexcl=nexcl,
                n_images=(len(Q) if kind == 'point' else None), sec=round(time.time() - t0, 1))


if __name__ == '__main__':
    key, kth, kind, rho0 = sys.argv[1], int(sys.argv[2]), sys.argv[3], float(sys.argv[4])
    zw = float(sys.argv[5]) if len(sys.argv) > 5 else None
    mb = int(sys.argv[6]) if len(sys.argv) > 6 else 30_000_000
    print(json.dumps(run(key, kth, kind, rho0, zw, mb), ensure_ascii=False), flush=True)
