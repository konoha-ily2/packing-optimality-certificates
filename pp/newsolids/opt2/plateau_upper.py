"""NS5 stage 0: upper bounds for the 3 plateau cases (pr5l3incub_n03, ap12incub_n03, ap12incub_n04) by configurations at s* itself (12/02 afternoon, written by Claude (Opus 5.5), before review).

ap12 (s* = 2r cos(pi/24)): the axis of the antiprism is the x-axis of the cube, and the normals (7.5° + 15°k) of the sides of the 24-gon of the cross-section
  (the vertices of the upper and lower 12-gons, every 15°) point along y and z (R0: u = (cos 7.5°, sin 7.5°, 0) -> e_y, v = (-sin 7.5°, cos 7.5°, 0) -> e_z, e_z -> e_x).
  The widths along y and z are exactly 2r cos 7.5° = s*. The n pieces are stacked along x, each of thickness h (centres x_i = -s*/2 + h/2 + i·h, n·h <= s*).
  Neighbours are separated by the planes x = const (the planes of the regular 12-gons). The same form as the recorded configurations.
pr5l3 (s* = 3): the axis of the pentagonal prism is the z-axis (length 3 = s* exactly, z in [-3/2, 3/2]). The cross-section is the 2-dimensional problem of placing 3 regular pentagons of side 1
  in a square of side 3; maximising the margin (the minimum of the gaps to the walls and between pairs) in floating point gives 0.0303.
  The centres are rounded to rationals and the turns to the Cayley form with rational t (cos = (1-t^2)/(1+t^2), sin = 2t/(1+t^2)); intervals (mpmath iv, 60 digits) then
  check the margins at the walls and that each pair is separated by the normal of a side of a pentagon.
The results are appended to plateau_upper.jsonl, one line each."""
import os, json, time
import sympy as sp
import mpmath as mp
import exact_upper as EU

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'plateau_upper.jsonl')


def ap12(n):
    V = EU.piece('ap12')
    r = 1 / (2 * sp.sin(sp.pi / 12))
    sstar = 2 * r * sp.cos(sp.pi / 24)
    h = 2 * V[0][2]                       # the upper facet is z = h/2
    c, s_ = sp.cos(sp.pi / 24), sp.sin(sp.pi / 24)
    # rows of R0: x-component = v_z, y-component = u·v, z-component = v'·v
    R0 = sp.Matrix([[0, 0, 1], [c, s_, 0], [-s_, c, 0]])
    assert sp.simplify(R0 * R0.T - sp.eye(3)) == sp.zeros(3) and sp.simplify(R0.det() - 1) == 0
    RV = [R0 * sp.Matrix(v) for v in V]
    res = dict(case='ap12incub_n%02d' % n, s_star=str(sstar), s_star_float=str(sp.N(sstar, 30)), h=str(sp.N(h, 20)))
    # the maximum and minimum along y and z are exactly ±s*/2 (equality by the zero test of EU.sign = minimal polynomial)
    for i in (1, 2):
        vals = [RV[k][i] for k in range(len(V))]
        mx = [EU.sign(sstar / 2 - v) for v in vals]; mn = [EU.sign(v + sstar / 2) for v in vals]
        assert min(mx) == 0 and min(mn) == 0, (i, mx, mn)
        res['axis%d_touch' % i] = [mx.count(0), mn.count(0)]
    # x: the piece has z in [-h/2, h/2], so with centre x_i it occupies [x_i - h/2, x_i + h/2]. The n pieces occupy [-s*/2, -s*/2 + n h], a subset of [-s*/2, s*/2]
    assert all(EU.sign(RV[k][0] - h / 2) <= 0 and EU.sign(RV[k][0] + h / 2) >= 0 for k in range(len(V)))
    slack = sstar - n * h
    assert EU.sign(slack) > 0
    res['x_slack'] = str(sp.N(slack, 15))
    # separation: piece i has x in [-s*/2 + i h, -s*/2 + (i+1) h]; neighbours only touch in the plane x = -s*/2 + (i+1) h (the interiors are disjoint)
    res['ok'] = True
    return res


def down(x, k=8):
    """Lower bounds are printed rounded down (12/02, remark 13 of B7: nstr rounds to nearest and printed 0.03030748 as 0.0303075, which is too large)."""
    return str(mp.floor(x * 10**k) / 10**k)


def pr5l3():
    iv = mp.iv; iv.dps = 60
    # the configuration that maximises the margin in floating point (2 coordinates of the centre and 1 turn, × 3, Nelder-Mead on p5), rounded to rationals
    P = [(sp.Rational(7814, 10000), sp.Rational(1670, 10000), 0.6285225855769958),
         (sp.Rational(-4176, 10000), sp.Rational(-7804, 10000), 0.31202794657790733),
         (sp.Rational(-6604, 10000), sp.Rational(7814, 10000), 0.942490561215864)]
    R5 = 1 / (2 * iv.sin(iv.pi / 5))
    base = [(R5 * iv.cos(2 * iv.pi * k / 5), R5 * iv.sin(2 * iv.pi * k / 5)) for k in range(5)]
    polys, rows = [], []
    for cx, cy, a in P:
        t = sp.nsimplify(round(float(mp.tan(a / 2)), 6), rational=True)      # tan(a/2) of the turning angle as a rational
        ca, sa = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        I = lambda q: iv.mpf(q.p) / q.q
        C, S_, X, Y = I(ca), I(sa), I(cx), I(cy)
        polys.append([(C * x - S_ * y + X, S_ * x + C * y + Y) for x, y in base])
        rows.append(dict(c=[str(cx), str(cy)], t=str(t)))
    lo = lambda v: mp.make_mpf(v._mpi_[0]); hi = lambda v: mp.make_mpf(v._mpi_[1])
    wall = min(min(mp.mpf(1.5) - hi(x), lo(x) + mp.mpf(1.5)) for Q in polys for p in Q for x in p)
    assert wall > 0
    # lower ends of the intervals for the 12 wall conditions (3 pieces × 4 walls) (12/02, remarks 9 and 19 of B7)
    walls = {}
    for i, Q in enumerate(polys):
        for ax, nm in ((0, 'x'), (1, 'y')):
            walls['P%d %s+' % (i + 1, nm)] = down(min(mp.mpf(1.5) - hi(p[ax]) for p in Q))
            walls['P%d %s-' % (i + 1, nm)] = down(min(lo(p[ax]) + mp.mpf(1.5) for p in Q))
    gaps, sep = {}, {}
    for i in range(3):
        for j in range(i + 1, 3):
            best = None
            for (ia, A), (ib, B) in (((i, polys[i]), (j, polys[j])), ((j, polys[j]), (i, polys[i]))):
                for k in range(5):
                    e = (A[(k + 1) % 5][0] - A[k][0], A[(k + 1) % 5][1] - A[k][1])
                    nrm = (e[1], -e[0])                       # outward (the vertices are counterclockwise)
                    d = lambda p: nrm[0] * p[0] + nrm[1] * p[1]
                    g = min(lo(d(p)) for p in B) - max(hi(d(p)) for p in A)   # the sides have length 1, so |nrm| is about 1
                    if best is None or g > best:
                        best, which = g, 'P%d, outward normal of the side %d->%d (vertices at the directions a+72°k, the normal at a+36°+72°·%d)' % (ia + 1, k, (k + 1) % 5, k)
            assert best > 0, (i, j, best)
            gaps['%d-%d' % (i, j)] = down(best)
            sep['%d-%d' % (i, j)] = which
    return dict(case='pr5l3incub_n03', s_star='3', pieces=rows, z='[-3/2, 3/2] (length 3 = s*)',
                wall_margin=down(wall), walls=walls, pair_gaps=gaps, pair_sep=sep,
                note='the gaps are measured with a normal of length |side|, about 1 (interval), so they are not the distances themselves; only > 0 is used', ok=True)


if __name__ == '__main__':
    t0 = time.time()
    out = [ap12(3), ap12(4), pr5l3()]
    with open(OUT, 'a', encoding='utf-8') as f:
        for r in out:
            r['when'] = time.strftime('%Y-%m-%d %H:%M'); r['sec_total'] = round(time.time() - t0, 1)
            line = json.dumps(r, ensure_ascii=False); print(line); f.write(line + '\n')
