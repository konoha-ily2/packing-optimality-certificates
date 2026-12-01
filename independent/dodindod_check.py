"""P1k step 2: independent check of the equality s* = s0 for dodindod (two regular dodecahedra in a regular dodecahedron, n=2).
The common procedure is in symeq.py. Run: python -X utf8 dodindod_check.py   (from the independent/ directory)
"""
import sys
from fractions import Fraction as Fr

import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symeq  # noqa: E402
import verdict  # noqa: E402


def get_config(K, L, fld):
    E = lambda k: L.from_json(fld['elems'][k])
    q = [L.one, E('a'), E('b'), E('c')]
    t = [E('t0'), E('t1'), E('t2')]
    return q, [('t = (t0,t1,t2)', t), ('t = (t0,t1,t2)/2', [L.scal(u, Fr(1, 2)) for u in t])]


CFG = dict(
    name='dodindod', kind='dod',
    poly='f6_dodindod_poly.json', field='f6_dodindod_field.json',
    local='f6_dodindod_local.json', far='f6_dodindod_far.json', far_boxes='f6_dodindod_far.boxes.jsonl.gz',
    interval=(Fr(19875, 10000), Fr(19876, 10000)),
    paper_roots='second largest of the 6 real roots (one root above it)',
    paper_dec='1.9875980855049947651',
    get_r5=lambda K, L, fld: L.from_json(fld['elems']['r5']),
    get_config=get_config,
    rho0='1/32', paper_T='135/64',
    paper_far='110,651, 52,461, 2,866, 8 (neighbourhood boxes 72)',
    paper_sbar=Fr(9937990427, 5 * 10 ** 9), paper_sup='1.9875980855049965076',
)

if __name__ == '__main__':
    R = symeq.run(CFG)
    print(R)
    sys.exit(verdict.symmetric(R, CFG))
