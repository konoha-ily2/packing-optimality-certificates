"""P1kc: independently check the far -> neighbourhood handover of tetintet.
Whether the L leaves ([map, lo, hi, 'L', centre name]) of the far record d40x_far.boxes.jsonl.gz satisfy the conditions of Sec. 3.5 of the paper:
  (a) the box of n lies in N_1 = [0,3/8] x [0,1/32] (the centres of the points lie in [0,1/32]^2), k_N = 0, and the side agrees with the side of the centre
  (b) w = conj(q_c) (x) q (q runs over the 8 vertices of the box of R; chart ch has q_ch = 1 and the other 3 components = coordinate/2^30): the sign of w0 is constant over the 8 vertices (q and -q are the same rotation, so the sign itself does not matter) and |w_i| <= |w0|/32
The centre q_c is taken from header['centers'] of d40x_local.json (5 components x 4 elements of Q(g)) and held as intervals by evaluating at an interval of g (2^-300).
Run: python -X utf8 p1kc_tet_handover.py   (from the independent/ directory)
"""
import gzip, json, itertools, collections, time, os
from fractions import Fraction as Fr
G = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates') + os.sep
T0 = time.time()
loc = json.load(open(G + 'd40x_local.json', encoding='utf8'))
H = loc['header']
Q5 = H['Q5']                       # from the highest degree
def P(x): 
    s = Fr(0)
    for c in Q5: s = s * x + c
    return s
lo, hi = Fr(1953, 1000), Fr(1954, 1000)
# Interval of g: the g for which s0(g) lies in [1.9535,1.9536] (same as Sec. 1.4 of step 2). s0 = header['s0'] as a polynomial in g
def ev(coefs, g):
    return sum(Fr(c) * g ** i for i, c in enumerate(coefs))
a, b = Fr(0), Fr(1)
roots = []
# Pick the real roots (g) of P in [-5,5] from sign changes at steps of 1/1000, and select the one with s0(g) in [1.9535, 1.9536]
xs = [Fr(i, 1000) for i in range(-5000, 5001)]
cand = []
for u, v in zip(xs, xs[1:]):
    pu, pv = P(u), P(v)
    if pu == 0 or pu * pv < 0:
        cand.append((u, v))
good = []
for u, v in cand:
    for _ in range(330):
        m = (u + v) / 2
        if P(u) * P(m) <= 0: v = m
        else: u = m
    s = ev(H['s0'], u)
    if Fr(19535, 10000) < s < Fr(19536, 10000): good.append((u, v))
print('real roots of Q5 (number picked at steps of 1/1000)', len(cand), ' roots with s0(g) in the interval', len(good), ' g ~', float(good[0][0]))
assert len(good) == 1
gl, gh = good[0]; EPS = gh - gl
def ivl(coefs):
    # For a polynomial that is not monotone on the interval [gl,gh]: put g at the single point gl and enclose with error <= EPS * sum i|c_i|(max|g|)^(i-1)
    m = max(abs(gl), abs(gh), Fr(1))
    err = EPS * sum(i * abs(Fr(c)) * m ** (i - 1) for i, c in enumerate(coefs) if i > 0)
    v = ev(coefs, gl)
    return (v - err, v + err)
cen = {}
for nm, side, comps, kind in H['centers']:
    cen[nm] = (side, kind, [ivl(c) for c in comps])
def imul(x, y):
    p = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]); return (min(p), max(p))
def iadd(x, y): return (x[0]+y[0], x[1]+y[1])
def ineg(x): return (-x[1], -x[0])
def qbar_mul(c, q):    # conj(c) (x) q, c is 4 intervals, q is 4 rationals
    cw, cx, cy, cz = c; cx, cy, cz = ineg(cx), ineg(cy), ineg(cz)
    w, x, y, z = [(Fr(t), Fr(t)) for t in q]
    def s(*ts):
        r = (Fr(0), Fr(0))
        for t in ts: r = iadd(r, t)
        return r
    return [s(imul(cw, w), ineg(imul(cx, x)), ineg(imul(cy, y)), ineg(imul(cz, z))),
            s(imul(cw, x), imul(cx, w), imul(cy, z), ineg(imul(cz, y))),
            s(imul(cw, y), imul(cy, w), imul(cz, x), ineg(imul(cx, z))),
            s(imul(cw, z), imul(cz, w), imul(cx, y), ineg(imul(cy, x)))]
DEN = 2 ** 30
def chart_q(ch, lo_, hi_):
    out = []
    for corner in itertools.product(*[(lo_[m], hi_[m]) for m in range(3)]):
        q, m = [], 0
        for pos in range(4):
            if pos == ch: q.append(Fr(1))
            else: q.append(Fr(corner[m], DEN)); m += 1
        out.append(q)
    return out
R0 = Fr(1, 32)
cnt = collections.Counter(); bad = []
minratio = {}
for line in gzip.open(G + 'd40x_far.boxes.jsonl.gz', 'rt', encoding='utf8'):
    x = json.loads(line)
    if 'recs' not in x: continue
    nlo, nhi = [Fr(v, DEN) for v in x['lo']], [Fr(v, DEN) for v in x['hi']]
    kN = Fr(x['kN'][0], x['kN'][1]) if isinstance(x['kN'], list) else Fr(x['kN'])
    for r in x['recs']:
        for lf in r['leaves']:
            if lf[3] != 'L': continue
            ch, llo, lhi, _, nm = lf
            side, kind, c = cen[nm]
            ok = (side == r['side'])
            ok_n = (nlo[0] >= 0 and nlo[1] >= 0 and nhi[1] <= R0 and (nhi[0] <= Fr(3, 8) if kind == 'tube' else nhi[0] <= R0) and kN == 0)
            ok_w = True
            sg = set()
            for q in chart_q(ch, llo, lhi):
                w = qbar_mul(c, q)
                if w[0][0] > 0: sg.add(1); w0 = w[0][0]
                elif w[0][1] < 0: sg.add(-1); w0 = -w[0][1]
                else: ok_w = False; continue
                for i in (1, 2, 3):
                    if not (max(abs(w[i][0]), abs(w[i][1])) <= R0 * w0): ok_w = False
                    rt = max(abs(w[i][0]), abs(w[i][1])) / w0
                    if rt > minratio.get(nm, 0): minratio[nm] = rt
            if len(sg) != 1: ok_w = False
            cnt['L'] += 1; cnt[nm] += 1; cnt['w0<0' if -1 in sg else 'w0>0'] += 1
            if not (ok and ok_n and ok_w):
                cnt['bad'] += 1; bad.append((x['lo'], x['hi'], r['side'], lf, ok, ok_n, ok_w))
print('L leaves', cnt['L'], '(by centre', {k: v for k, v in cnt.items() if k not in ('L', 'bad')}, '), not satisfying the conditions', cnt['bad'])
print('largest |w_i|/w0 (upper limit 1/32 = 0.03125):', {k: float(v) for k, v in minratio.items()})
for b in bad[:5]: print('  failed', b)
print('time %.1f s' % (time.time() - T0))

# final verdict (added in v1.1.0, see verdict.py)
import sys  # noqa: E402
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verdict  # noqa: E402
far_L = json.load(open(G + 'd40x_far.json', encoding='utf8'))['leaves']['L']
sys.exit(verdict.handover(dict(n_L=cnt['L'], far_L=far_L, bad=cnt['bad'])))
