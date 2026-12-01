"""Test of verdict.py (added in v1.1.0): the results of the recorded runs pass, broken copies fail.

The 'good' dictionaries are the final result lines of the runs of 2026-11-30 / 12-01 (dodindod, octinoct,
icoinico; for cubindod and tetintet the values printed by those runs). Takes well under a second.
Run: python -X utf8 test_verdict.py   (from the independent/ directory). Exit code 0 = all tests behaved as expected.
"""
import copy
import io
import os
import sys
from contextlib import redirect_stdout

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verdict  # noqa: E402
from dodindod_check import CFG as CFG_DOD  # noqa: E402
from octinoct_check import CFG as CFG_OCT  # noqa: E402
from icoinico_check import CFG as CFG_ICO  # noqa: E402

DOD = {'UP': {'zero': 10, 'neg': 470, 'contacts': 5, 'faces': [6, 9, 11], 'sep': 10, 'json_match': True, 'rows_zero_json': 5, 'rows_neg_json': 235, 't': 't = (t0,t1,t2)'}, 'EK': {'zero': 4, 'pos': 0, 'neg': 0, 'n': 4, 'mism': [], 'their': 4, 'ez_match': True}, 'LOC': {'n_ok': 72, 'n': 72, 'pure': 17, 'cover': True, 'fails': []}, 'CTRL': {'S0 + 2^-100': (0, 64), 'S0 - 2^-100': (64, 64)}, 'CONST': {'rho': True, 'dS': 1.036559891996622e-17, 'dS_sign': 1, 'T': True, 'far': (110651, 52461, 2866, 8), 'kinds': {'D': 2866, 'L': 8, 'A': 52461}, 'Lleaves': True, 'enc': True, 'dec': True, 'roots': (6, 1)}}
OCT = {'UP': {'zero': 8, 'neg': 88, 'contacts': 4, 'faces': [1, 5, 7], 'sep': 7, 'json_match': True, 'rows_zero_json': 4, 'rows_neg_json': 44, 't': 't = (t0,t1,t2)'}, 'EK': {'zero': 2, 'pos': 2, 'neg': 8, 'n': 12, 'mism': [], 'their': 12, 'ez_match': True}, 'LOC': {'n_ok': 1061, 'n': 1061, 'pure': 58, 'cover': True, 'fails': []}, 'CTRL': {'S0 + 2^-100': (0, 109), 'S0 - 2^-100': (109, 109)}, 'CONST': {'rho': True, 'dS': 6.384470626892412e-18, 'dS_sign': 1, 'T': True, 'far': (877133, 437895, 673, 8), 'kinds': {'D': 673, 'A': 437895, 'L': 8}, 'Lleaves': True, 'enc': True, 'dec': True, 'roots': (8, 1)}}
ICO = {'UP': {'zero': 10, 'neg': 470, 'contacts': 5, 'faces': [0, 4, 9, 12], 'sep': 2, 'json_match': True, 'rows_zero_json': 5, 'rows_neg_json': 235, 't': 't = T/det M'}, 'EK': {'zero': 7, 'pos': 2, 'neg': 3, 'n': 12, 'mism': [], 'their': 12, 'ez_match': True}, 'LOC': {'n_ok': 174, 'n': 174, 'pure': 18, 'cover': True, 'fails': []}, 'CTRL': {'S0 + 2^-100': (0, 39), 'S0 - 2^-100': (39, 39)}, 'CONST': {'rho': True, 'dS': 4.647521664001859e-18, 'dS_sign': 1, 'T': True, 'far': (257621, 128072, 740, 8), 'kinds': {'D': 740, 'A': 128072, 'L': 8}, 'Lleaves': True, 'enc': True, 'dec': True, 'roots': (14, 1)}}
CUB = dict(dec=True, pst=True, ratio=True, mism=[], ez_match=True, n_cands=30, n_zero=16, cover=True,
           n_boxes=24, n_own=24, n_orig=24, rho=True, dS_sign=1, T=True, T_range=True,
           far=(33811, 16383, 524, 8), kinds={'D': 524, 'A': 16383, 'L': 8}, Lleaves=True, nL=8,
           enc_lo=True, enc_up=True, s60=True, ctrl={'S0 + 2^-100': (0, 24), 'S0 - 2^-100': (24, 24)})
_PER = {'T_S': 4474, "T_S'": 13845, 'P_23': 1373, 'P_13': 2071, 'P_cyc1': 1023, 'P_cyc2': 5368, 'T_C': 792}
_UP1 = dict(zero=15, neg=17, pos=0, gap=0, Fsum=0, one=True)
TET = dict(limit=0, P_s0=True, n_in=1, n_above=0, dec=True, s1A_sign=0,
           up={'1/100': dict(_UP1), '1/10': dict(_UP1), '1/4': dict(_UP1)},
           arc=[(i, 0 if i <= 9 else 1, 0 if i <= 9 else 1) for i in range(13)], cover=True,
           n_leaves=28946, n_checked=28946, n_ok=28946, per={c: (n, n, n) for c, n in _PER.items()},
           ctrl={'+2^-100': (3, 400), '-2^-100': (400, 400)}, far=(3780122, 154697, 72810, 268),
           R0='1/32', H_MAX='3/8', BETA='-25/32')
HAND = dict(n_L=268, far_L=268, bad=0)


def run(fn, *a):
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = fn(*a)
    return rc, buf.getvalue().strip()


def broken(base, path, value):
    d = copy.deepcopy(base)
    cur = d
    for k in path[:-1]:
        cur = cur[k]
    cur[path[-1]] = value
    return d


SYM = [(DOD, CFG_DOD), (OCT, CFG_OCT), (ICO, CFG_ICO)]
SYM_BROKEN = [
    (('LOC', 'n_ok'), 71, 'one box not accepted'),
    (('LOC', 'n'), 0, 'no boxes'),
    (('LOC', 'cover'), False, 'boxes do not cover'),
    (('EK', 'n'), 0, 'no candidates'),
    (('EK', 'zero'), 0, 'no e_k = 0'),
    (('EK', 'mism'), [3], 'contacts <=> e_k = 0 broken'),
    (('UP', 'json_match'), False, 'contacts differ'),
    (('CTRL', 'S0 + 2^-100'), (64, 64), 'control does not bite'),
    (('CTRL', 'S0 - 2^-100'), (0, 0), 'empty control'),
    (('CONST', 'dS_sign'), 0, 'Sbar = C0 s0'),
    (('CONST', 'dec'), False, 'decimals'),
    (('CONST', 'enc'), False, 'enclosure'),
    (('CONST', 'far'), (0, 0, 0, 0), 'far numbers'),
    (('CONST', 'Lleaves'), False, 'L leaves outside'),
]
CUB_BROKEN = [('n_own', 23), ('n_boxes', 0), ('cover', False), ('dS_sign', -1), ('far', (33811, 16383, 524, 9)),
              ('mism', [5]), ('n_cands', 0), ('s60', False), ('ctrl', {'S0 + 2^-100': (24, 24), 'S0 - 2^-100': (24, 24)}),
              ('kinds', {'A': 16383, 'D': 524, 'L': 7})]
TET_BROKEN = [('limit', 50), ('n_ok', 28945), ('n_leaves', 0), ('n_checked', 400), ('cover', False), ('P_s0', False),
              ('s1A_sign', 1), ('up', {}), ('arc', []), ('far', (0, 0, 0, 0)), ('R0', '1/16'),
              ('ctrl', {'+2^-100': (400, 400), '-2^-100': (400, 400)}),
              ('per', {'T_S': (4473, 4474, 4474)})]
HAND_BROKEN = [('bad', 1), ('n_L', 0), ('far_L', 267)]


def main():
    nfail = 0
    ntest = 0

    def expect(rc_want, label, fn, *a):
        nonlocal nfail, ntest
        ntest += 1
        rc, out = run(fn, *a)
        good = (rc == rc_want) and out.startswith('RESULT: PASS' if rc_want == 0 else 'RESULT: FAIL')
        if not good:
            nfail += 1
            print('UNEXPECTED:', label, 'exit', rc, '|', out)

    for R, CFG in SYM:
        expect(0, CFG['name'] + ' recorded', verdict.symmetric, R, CFG)
        for path, v, why in SYM_BROKEN:
            expect(1, '%s broken: %s' % (CFG['name'], why), verdict.symmetric, broken(R, path, v), CFG)
    expect(0, 'cubindod recorded', verdict.cubindod, CUB)
    for k, v in CUB_BROKEN:
        expect(1, 'cubindod broken: %s' % k, verdict.cubindod, broken(CUB, (k,), v))
    expect(0, 'tetintet recorded', verdict.tetintet, TET)
    for k, v in TET_BROKEN:
        expect(1, 'tetintet broken: %s' % k, verdict.tetintet, broken(TET, (k,), v))
    up = copy.deepcopy(TET)
    up['up']['1/10']['pos'] = 1
    expect(1, 'tetintet broken: a positive inequality', verdict.tetintet, up)
    expect(0, 'handover recorded', verdict.handover, HAND)
    for k, v in HAND_BROKEN:
        expect(1, 'handover broken: %s' % k, verdict.handover, broken(HAND, (k,), v))
    print('%d tests, %d unexpected' % (ntest, nfail))
    print('RESULT: PASS (test_verdict)' if nfail == 0 else 'RESULT: FAIL (test_verdict)')
    return 1 if nfail else 0


if __name__ == '__main__':
    sys.exit(main())
