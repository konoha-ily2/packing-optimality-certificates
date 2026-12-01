"""P1k step 2: independent check of the equality s* = s0 for octinoct (two regular octahedra in a regular octahedron, n=2).
The common procedure is in symeq.py. Run: python -X utf8 octinoct_check.py   (from the independent/ directory)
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
    name='octinoct', kind='oct',
    poly='f6_octinoct_poly.json', field='f6_octinoct_field.json',
    local='f6_octinoct_local.json', far='f6_octinoct_far.json', far_boxes='f6_octinoct_far.boxes.jsonl.gz',
    interval=(Fr(19331, 10000), Fr(19332, 10000)),
    paper_roots='P_u(s^2), second largest of the 4 positive roots (one root above it)',
    paper_dec='1.9331195811606003609', D_const=2,
    get_config=get_config,
    rho0='1/128', paper_T='11/16',
    paper_far='877,133, 437,895, 673, 8 (neighbourhood boxes 1,061)',
    paper_sbar=Fr(1933119581, 10 ** 9), paper_sup='1.9331195811606035821',
)

if __name__ == '__main__':
    R = symeq.run(CFG)
    print(R)
    sys.exit(verdict.symmetric(R, CFG))
