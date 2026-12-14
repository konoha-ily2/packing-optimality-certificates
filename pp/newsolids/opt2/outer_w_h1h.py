"""NS5 stage 0: interval check outside the neighbourhood (a copy of run of outer_iv.py with the removal of the "left tube" ltube added). 12/02 06:25, Opus 5.5.

ltube: removes the images of the left tube q = (1, z·e) ⊗ (1, u on the 2 axes other than e) ⊗ q* of local_w.py. For an image g R* h (the same pairs as in outer_iv)
let p = conj(q_g) ⊗ q ⊗ conj(q* ⊗ q_h) = (1, z·e) ⊗ (1, u). Then p is proportional to (1, ...), the turn is z = p_e/p_w, and
|u|^2 = (sum of squares of the other 2 components)/(p_w^2 + p_e^2) (the components of (1,z e)⊗(1,u) have the form (1, u ± z u', z, u' ∓ z u), and
the sum of squares of the other 2 components is (1+z^2)|u|^2). The condition for removal has the same form as for the tube of outer_iv: |u|_2 <= 0.999 rho0 and |z| <= 0.999 zw throughout the box.
tube and point are the same as in outer_iv.
Usage: python -X utf8 outer_w.py CASE THETA_INDEX tube|ltube rho0 zw [e (axis of ltube, default 1) [maximal number of boxes]]"""
import sys, time, json
import numpy as np
import sympy as sp
from scipy.spatial.transform import Rotation as Rot
import centre_iv_h1h as C
import exact_upper as EU
from outer_iv_h1h import cube_group, piece_group, Lmat, Rmat, wxyz, conj


def run(key, kth, kind, rho0, zw=None, maxbox=30_000_000, width0=0.41422, batch=20000, e=1):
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
            if kind == 'tube':
                Ps.append(Lmat(conj(wxyz(g @ Rs))) @ Rmat(conj(wxyz(h))))
            else:   # ltube: p = conj(q_g) ⊗ q ⊗ conj(q* ⊗ q_h), turn = (p_w, p_e), tilt = the other 2 components
                Ps.append(Lmat(conj(wxyz(g))) @ Rmat(conj(wxyz(Rs @ h))))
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
                ra = 3 if kind == 'tube' else e + 1
                tl = [j for j in (1, 2, 3) if j != ra]
                A_ = (sq_lo[0] + sq_lo[ra]) * (1 - 1e-12); B_ = (sq_hi[tl[0]] + sq_hi[tl[1]]) * (1 + 1e-12)
                ex |= (A_ * (1 - c2) > c2 * B_) & (abs_hi[ra] * (1 + 1e-12) < zt * abs_lo[0])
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
    key, kth, kind, rho0, zw = sys.argv[1], int(sys.argv[2]), sys.argv[3], float(sys.argv[4]), float(sys.argv[5])
    e = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    mb = int(sys.argv[7]) if len(sys.argv) > 7 else 30_000_000
    r = run(key, kth, kind, rho0, zw, mb, e=e)
    r['axis'] = e if kind == 'ltube' else None
    print(json.dumps(r, ensure_ascii=False), flush=True)
