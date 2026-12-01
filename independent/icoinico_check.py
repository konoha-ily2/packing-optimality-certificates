"""P1k step 2: independent check of the equality s* = s0 for icoinico (two regular icosahedra in a regular icosahedron, n=2).
The common procedure is in symeq.py. Run: python -X utf8 icoinico_check.py   (from the independent/ directory)

Format of field3: an element of the ring Q[x, r, y]/(r^2 - 5, y^2 - D) is u + r*ur5 + y(v + r*vr5) (the polynomials in x are not reduced by f).
Reducing by f makes the coefficients very large (degree 48, leading coefficient of 23 digits), so multiplication is done without reducing (ufield.UL).
The signs are determined on the interval of x = s0; only the test for 0 is done after mapping to an element of K reduced by f, and
sqrt5 = +-A*B^{-1} (from the factor A + sqrt5 B of f over Q(sqrt5), with the sign that makes the value positive) and D are made elements of K and decided exactly.
It is run in the "interval form" of symeq (orders 0 and 1 of the candidate polynomial exact, order 2 and above rational intervals).
"""
import os
import sys
import time
from fractions import Fraction as Fr
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symeq  # noqa: E402
import verdict  # noqa: E402
from lfield import kx_inv, LX  # noqa: E402
from ufield import UL  # noqa: E402

_C = {}


def r5_in_K(K, fld):
    if 'r5' in _C:
        return _C['r5']
    t = time.time()
    A = K.from_json(fld['sqrt5_factor']['A'])
    B = K.from_json(fld['sqrt5_factor']['B'])
    r = K.mul(A, kx_inv(K, B))
    if K.sign(r) < 0:
        r = K.neg(r)
    assert K.is_zero(K.sub(K.mul(r, r), K.const(5))), 'needs a decision: (A/B)^2 != 5'
    symeq.say('sqrt5 as an element of K: +-A*B^{-1} (from the factor A + sqrt5 B of f), inverse of B by extended Euclid, (A/B)^2 = 5 exactly: %.1f s'
              % (time.time() - t))
    _C['r5'] = r
    return r


def make_L(K, fld):
    r5 = r5_in_K(K, fld)
    Dk = K.add(K.from_json(fld['D']['a']), K.mul(r5, K.from_json(fld['D']['r5'])))
    Lred = LX(K, Dk)
    a, b = fld['D']['a'], fld['D']['r5']
    da, db = int(a['den']), int(b['den'])
    Dd = da * db // gcd(da, db)
    Da = [int(c) * (Dd // da) for c in a['num_low_to_high']]
    Db = [int(c) * (Dd // db) for c in b['num_low_to_high']]
    L = UL(K, Lred, r5, (Da, Db, Dd))
    symeq.say('ring: Q[x, sqrt5, sqrt(D)] not reduced by f (ufield.UL). D > 0 was checked:', K.sign(Dk) > 0)
    return L


def ring_el(L, e):
    return L.from_parts([e['u'], e['ur5'], e['v'], e['vr5']])


def get_config(K, L, fld):
    E = lambda k: ring_el(L, fld['elems'][k])
    q = [E('q0'), E('q1'), E('q2'), E('q3')]
    T = [E('T0'), E('T1'), E('T2')]
    m = E('detM')
    symeq.say('configuration: q = (q0..q3) (not normalised), t = T/det M (no inverse is formed; the inequalities are multiplied by (det M)^2 to compare)')
    return q, [('t = T/det M', T, m)]


def load_wset(K, L, lst):
    """Weights of a set w*_k = n_k / d (it is checked that d is common to the set)."""
    ds = [e['d'] for e in lst]
    assert all(d == ds[0] for d in ds), 'needs a decision: d is not common within the set'
    return [ring_el(L, e['n']) for e in lst], ring_el(L, ds[0])


CFG = dict(
    name='icoinico', kind='ico',
    poly='f6_icoinico_poly.json', field='f6_icoinico_field3.json',
    local='f6_icoinico_local.json', far='f6_icoinico_far.json', far_boxes='f6_icoinico_far.boxes.jsonl.gz',
    interval=(Fr(19630, 10000), Fr(19631, 10000)),
    paper_roots='second largest of the 14 real roots (one root above it, 1.96414...)',
    paper_dec='1.9630860471342910364',
    make_L=make_L,
    get_r5=lambda K, L, fld: L.r5(),
    get_config=get_config, load_wset=load_wset, interval_mode=True, fast_levels=True,
    rho0='1/128', paper_T='41/32',
    paper_far='257,621, 128,072, 740, 8 (neighbourhood boxes 174)',
    paper_sbar=Fr(1963086047, 10 ** 9), paper_sup='1.9630860471342928804',
)

if __name__ == '__main__':
    R = symeq.run(CFG)
    print(R)
    sys.exit(verdict.symmetric(R, CFG))
