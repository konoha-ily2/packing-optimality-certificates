"""Final verdict of the scripts of independent/ (added in v1.1.0).

The scripts print their steps; a failed step that is not an `assert` only prints False or a count.
The functions here look at the collected results once more at the end, print one line
`RESULT: PASS` or `RESULT: FAIL (...)`, and return the exit code (0 = every check passed, 1 = otherwise).
An empty result (0 boxes, 0 leaves, 0 candidates) is a failure, not a pass.
`test_verdict.py` feeds these functions the results of the recorded runs (must pass) and broken copies (must fail).
"""
import re
from fractions import Fraction as Fr


def _paper_numbers(s):
    """'110,651, 52,461, 2,866, 8 (neighbourhood boxes 72)' -> [110651, 52461, 2866, 8, 72]."""
    return [int(t.replace(',', '')) for t in re.findall(r'\d{1,3}(?:,\d{3})*', s)]


def _finish(name, fails):
    if not __debug__:
        fails = ['python -O removes the assert statements of the checks; run without -O'] + list(fails)
    if fails:
        print('RESULT: FAIL (%s): %s' % (name, '; '.join(fails)), flush=True)
        return 1
    print('RESULT: PASS (%s)' % name, flush=True)
    return 0


def _ctrl(fails, up, down, what):
    """Control with the target moved by 2^-100: moved up, not everything may be accepted; moved down, everything is."""
    nacc, ntot = up
    if not (ntot > 0 and nacc < ntot):
        fails.append('control %s: target above s0 accepted %d / %d (must reject at least one)' % (what, nacc, ntot))
    nacc, ntot = down
    if not (ntot > 0 and nacc == ntot):
        fails.append('control %s: target below s0 accepted %d / %d (must accept all)' % (what, nacc, ntot))


def symmetric(R, CFG):
    """Result dictionary of symeq.run (dodindod, octinoct, icoinico and the two *_iv controls)."""
    f = []
    UP, EK, LOC, CTRL, C = R['UP'], R['EK'], R['LOC'], R['CTRL'], R['CONST']
    if UP['json_match'] is not True:
        f.append('(i) contacts differ from the field file')
    if not UP['contacts'] > 0:
        f.append('(i) no contact')
    if UP.get('rows_zero_json') is not None and UP['zero'] != 2 * UP['rows_zero_json']:
        f.append('(i) zero rows %s != 2 x %s' % (UP['zero'], UP['rows_zero_json']))
    if UP.get('rows_neg_json') is not None and UP['neg'] != 2 * UP['rows_neg_json']:
        f.append('(i) negative rows %s != 2 x %s' % (UP['neg'], UP['rows_neg_json']))
    if not (EK['n'] > 0 and EK['zero'] > 0 and EK['their'] > 0):
        f.append('(ii) empty set of candidates or no e_k = 0')
    if EK['mism'] != [] or EK['ez_match'] is not True:
        f.append('(ii) e_k = 0 does not match the contacts / the original candidates')
    paper = _paper_numbers(CFG['paper_far'])
    if not (LOC['n'] > 0 and LOC['n_ok'] == LOC['n']):
        f.append('(iii) accepted %d / %d boxes' % (LOC['n_ok'], LOC['n']))
    if len(paper) >= 5 and LOC['n'] != paper[4]:
        f.append('(iii) %d boxes, paper %d' % (LOC['n'], paper[4]))
    if LOC['cover'] is not True:
        f.append('(iii) the boxes do not cover the neighbourhood')
    _ctrl(f, CTRL['S0 + 2^-100'], CTRL['S0 - 2^-100'], '(boxes)')
    for k in ('rho', 'T', 'Lleaves', 'enc', 'dec'):
        if C[k] is not True:
            f.append('(iv) %s is not True' % k)
    if C['dS_sign'] != 1:
        f.append('(iv) Sbar - C0 s0 is not > 0')
    if list(C['far']) != paper[:4]:
        f.append('(iv) far numbers %s, paper %s' % (list(C['far']), paper[:4]))
    if C['kinds'] != {'A': C['far'][1], 'D': C['far'][2], 'L': C['far'][3]}:
        f.append('(iv) kinds of far leaves %s do not match the far numbers' % C['kinds'])
    return _finish(CFG['name'], f)


CUB_PAPER_FAR = (33811, 16383, 524, 8)
CUB_BOXES = 24


def cubindod(R):
    """Values collected at the end of part_boxes.py (cubindod_check.py)."""
    f = []
    for k in ('dec', 'pst', 'ratio', 'ez_match', 'cover', 'rho', 'T', 'T_range', 'Lleaves', 'enc_lo', 'enc_up', 's60'):
        if R[k] is not True:
            f.append('%s is not True' % k)
    if R['mism'] != []:
        f.append('(ii) exceptions to contacts <=> e_k = 0: %s' % R['mism'])
    if not (R['n_cands'] > 0 and R['n_zero'] > 0):
        f.append('(ii) empty set of candidates or no e_k = 0')
    if not (R['n_boxes'] == CUB_BOXES and R['n_own'] == R['n_boxes'] and R['n_orig'] == R['n_boxes']):
        f.append('(iii) accepted %d (own) and %d (original weights) of %d boxes, paper %d'
                 % (R['n_own'], R['n_orig'], R['n_boxes'], CUB_BOXES))
    if R['dS_sign'] != 1:
        f.append('(iv) Sbar - C0 s0 is not > 0')
    if tuple(R['far']) != CUB_PAPER_FAR:
        f.append('(iv) far numbers %s, paper %s' % (tuple(R['far']), CUB_PAPER_FAR))
    if R['kinds'] != {'A': R['far'][1], 'D': R['far'][2], 'L': R['far'][3]} or R['nL'] != R['far'][3]:
        f.append('(iv) kinds of far leaves %s do not match the far numbers' % R['kinds'])
    ctrl = R['ctrl']
    _ctrl(f, ctrl['S0 + 2^-100'], ctrl['S0 - 2^-100'], '(boxes)')
    return _finish('cubindod', f)


TET_PAPER_FAR = (3780122, 154697, 72810, 268)
TET_LEAVES = 28946


def tetintet(R):
    """Values collected at the end of tetintet_check.py."""
    f = []
    if R['limit']:
        f.append('trial run with P1K_LIMIT=%d: not all leaves were checked' % R['limit'])
    if not (R['P_s0'] is True and R['n_in'] == 1 and R['n_above'] == 0 and R['dec'] is True):
        f.append('(0) s0 is not the root of P of the paper')
    if R['s1A_sign'] != 0:
        f.append('(i) s1(R_A) != s0')
    if not R['up']:
        f.append('(i) no configuration was checked')
    for h, u in sorted(R['up'].items()):
        if not (u['one'] is True and u['pos'] == 0 and u['gap'] >= 0):
            f.append('(i) at h = %s: %s' % (h, u))
    if not R['arc'] or min(s for _, s, _ in R['arc']) < 0 or R['arc'][0][1] != 0:
        f.append('(ii) e_A + e_B on the arc: %s' % [(str(h), a) for h, a, _ in R['arc']])
    if R['cover'] is not True:
        f.append('(iii) the leaves do not cover the neighbourhood')
    if not (R['n_leaves'] == TET_LEAVES and R['n_checked'] == R['n_leaves'] and R['n_ok'] == R['n_leaves']):
        f.append('(iii) accepted %d of %d checked of %d leaves, paper %d'
                 % (R['n_ok'], R['n_checked'], R['n_leaves'], TET_LEAVES))
    for c, (a, n, hdr) in sorted(R['per'].items()):
        if not (a == n == hdr):
            f.append('(iii) centre %s: accepted %d / %d, header %d' % (c, a, n, hdr))
    _ctrl(f, R['ctrl']['+2^-100'], R['ctrl']['-2^-100'], '(leaves)')
    if tuple(R['far']) != TET_PAPER_FAR:
        f.append('(iv) far numbers %s, paper %s' % (tuple(R['far']), TET_PAPER_FAR))
    if not (Fr(R['R0']) == Fr(1, 32) and Fr(R['H_MAX']) == Fr(3, 8) and Fr(R['BETA']) == Fr(-25, 32)):
        f.append('(iv) r0, H_MAX, beta = %s, %s, %s' % (R['R0'], R['H_MAX'], R['BETA']))
    return _finish('tetintet', f)


def handover(R):
    """Counts of p1kc_tet_handover.py."""
    f = []
    if not (R['n_L'] > 0 and R['n_L'] == R['far_L'] == TET_PAPER_FAR[3]):
        f.append('%d L leaves checked, far record %s, paper %d' % (R['n_L'], R['far_L'], TET_PAPER_FAR[3]))
    if R['bad'] != 0:
        f.append('%d L leaves do not satisfy the conditions' % R['bad'])
    return _finish('tetintet handover', f)
