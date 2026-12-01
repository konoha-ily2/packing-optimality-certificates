"""Continuation of cubindod_check.py: acceptance of the 24 boxes (Lemma Q, order 1, h = 0, conclusion >=) and consistency of the constants."""
import numpy as np
from scipy.optimize import linprog

# ====================================================================== 6. intervals of the coefficients
say('== 5. (iii) the 24 boxes of the neighbourhood (Lemma Q)')
WID = Fr(1, 2 ** 200)


def ival_poly(Pd):
    """{monomial: element of K} -> {monomial: (lo, hi)} (the constant term is excluded)."""
    return {m: K.interval(v, WID) for m, v in Pd.items() if m != Z3}


tb = time.time()
for k, c in enumerate(cands):
    c['Phi_I'] = ival_poly(c['Phi'])
    c['A_I'] = [ival_poly(Aj) for Aj in c['A']]
    c['A0'] = [Aj.get(Z3, zero) for Aj in c['A']]
    c['absdet_I'] = K.interval(scal(c['det'], c['sdet']), WID)
say('intervals of the coefficients (width 2^-200): %.1f s' % (time.time() - tb))

loc = load('f6_cubindod_local.json')
RHO0 = Fr(1, 4096)
RHO1 = RHO0 + Fr(1, 2 ** 60)
assert Fr(loc['rho0']) == RHO0 and Fr(loc['rho1']) == RHO1
FACE_AX = {'x': 0, 'y': 1, 'z': 2}


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def bound_parts(CI, ax, sg, free, rngs, rb):
    """CI: {beta: interval} (beta != 0). Parts of a lower bound of G = sum C_beta rho^{|beta|-1} theta^beta.
    Returns: (lower end of the order-1 part at the 4 corners of the box, upper bound H of the size of order 2 and above). g = min(corners) - H.
    The order-1 part is of degree 1 in theta, so the minimum is at a corner. Order 2 and above is bounded by |theta^beta| <= 1 and rho <= rb."""
    corners = []
    for t1 in rngs[0]:
        for t2 in rngs[1]:
            th = [None] * 3
            th[ax] = Fr(sg)
            th[free[0]] = Fr(t1)
            th[free[1]] = Fr(t2)
            s = Fr(0)
            for i in range(3):
                C = CI.get(E3[i])
                if C is not None:
                    s += min(C[0] * th[i], C[1] * th[i])
            corners.append(s)
    H = Fr(0)
    for m, C in CI.items():
        deg = sum(m)
        if deg >= 2:
            H += rb ** (deg - 1) * max(abs(C[0]), abs(C[1]))
    return corners, H


def A_ok(c, ax, sg, free, rngs, rb):
    """Show A'_j(p*+rho theta) >= 0 on the box (A' = |det| W^2 A, so it is the same as A >= 0)."""
    for j in range(3):
        s0_ = sgn(c['A0'][j])
        if s0_ < 0:
            return False
        corners, H = bound_parts(c['A_I'][j], ax, sg, free, rngs, rb)
        m = min(corners) - H
        if s0_ == 0:
            if m < 0:
                return False
        else:
            a0lo = K.interval(c['A0'][j], WID)[0]
            if a0lo + rb * min(m, 0) < 0:
                return False
    return True


def accept(ws, ax, sg, free, rngs, rb):
    """ws: {candidate: positive weight (rational)}, multiplied onto Phi'_k. E = sum w e (exact sign), lower bound of g, A >= 0.
    Acceptance: E >= 0 and E + rb*min(g, 0) >= 0 (the cubindod term of Sec. 5.7 of the paper)."""
    Eel = zero
    for k, w in ws.items():
        Eel = add(Eel, scal(cands[k]['Phi'].get(Z3, zero), w))
    sE = sgn(Eel)
    if sE < 0:
        return False, 'E<0'
    for k in ws:
        if not A_ok(cands[k], ax, sg, free, rngs, rb):
            return False, 'A'
    CI = {}
    for k, w in ws.items():
        for m, C in cands[k]['Phi_I'].items():
            wc = (C[0] * w, C[1] * w)
            CI[m] = iadd(CI[m], wc) if m in CI else wc
    corners, H = bound_parts(CI, ax, sg, free, rngs, rb)
    g = min(corners) - H
    if sE == 0:
        ok = g >= 0
    else:
        Elo = K.interval(Eel, WID)[0]
        ok = Elo + rb * min(g, 0) >= 0
    return ok, g


boxes = []
for face, lst in loc['cert'].items():
    for b in lst:
        boxes.append((face, b))
say('number of boxes:', len(boxes))
cover_ok = True
for face in loc['cert']:
    q = sorted((tuple(b['box'][1]), tuple(b['box'][2])) for b in loc['cert'][face])
    cover_ok &= q == sorted([(('-1', '0'), ('-1', '0')), (('-1', '0'), ('0', '1')),
                             (('0', '1'), ('-1', '0')), (('0', '1'), ('0', '1'))])
    cover_ok &= all(Fr(b['box'][0]) == RHO1 for b in loc['cert'][face])
cover_ok &= sorted(loc['cert']) == sorted(['x=+1', 'x=-1', 'y=+1', 'y=-1', 'z=+1', 'z=-1'])
say('6 faces x 4 quadrants, upper end of rho = rho1 = 1/4096 + 2^-60 (the lower end is read as 0) -> covers the cube ||p - p*||_inf <= rho1:', cover_ok)

key2k = {(tuple(c['J']), tuple(c['alpha'])): k for k, c in enumerate(cands)}
their = [(tuple(c['J']), tuple(c['alpha'])) for c in loc['cands']]
their_ez = sum(1 for c in loc['cands'] if c['e_zero'])
say('of the original %d candidates, e_zero = %d. Of my own candidates (%d), e_k = 0 for %d'
    % (len(their), their_ez, len(cands), sum(1 for c in cands if c['e_sign'] == 0)))
common = [c for c in loc['cands'] if (tuple(c['J']), tuple(c['alpha'])) in key2k]
ez_match = all((c['e_zero'] == (cands[key2k[(tuple(c['J']), tuple(c['alpha']))]]['e_sign'] == 0)) for c in common)
say('for the %d common candidates, e_zero and my own e_k = 0 agree: %s' % (len(common), ez_match))

n_own = n_orig = n_single = 0
for face, b in boxes:
    ax = FACE_AX[face[0]]
    sg = 1 if face[2] == '+' else -1
    free = [i for i in range(3) if i != ax]
    rngs = [(Fr(b['box'][1][0]), Fr(b['box'][1][1])), (Fr(b['box'][2][0]), Fr(b['box'][2][1]))]
    rb = Fr(b['box'][0])
    usable = [k for k, c in enumerate(cands) if c['e_sign'] == 0 and A_ok(c, ax, sg, free, rngs, rb)]
    got = None
    for k in usable:
        ok, g = accept({k: Fr(1)}, ax, sg, free, rngs, rb)
        if ok:
            got = ({k: Fr(1)}, g)
            break
    if got is None and usable:
        Lm = []
        for k in usable:
            corners, H = bound_parts(cands[k]['Phi_I'], ax, sg, free, rngs, rb)
            Lm.append([float(cc - H) for cc in corners])
        Lm = np.array(Lm)
        scale = np.abs(Lm).max()
        nk = len(usable)
        res = linprog(np.r_[np.zeros(nk), -1.0],
                      A_ub=np.c_[-Lm.T / scale, np.ones(4)], b_ub=np.zeros(4),
                      A_eq=np.r_[np.ones(nk), 0.0].reshape(1, -1), b_eq=[1.0],
                      bounds=[(0, None)] * nk + [(None, None)], method='highs')
        if res.status == 0:
            ws = {usable[i]: Fr(round(res.x[i] * 2 ** 40), 2 ** 40)
                  for i in range(nk) if round(res.x[i] * 2 ** 40) > 0}
            ok, g = accept(ws, ax, sg, free, rngs, rb)
            if ok:
                got = (ws, g)
    own_ok = got is not None
    n_own += own_ok
    if own_ok and len(got[0]) == 1:
        n_single += 1
    # original weights (read as weights for Phi_k of the paper -> multiply by w/|det| to get Phi'_k = |det| W^4 Phi_k)
    try:
        tw = {key2k[their[int(kk)]]: Fr(w) for kk, w in b['w'].items()}
        if len(tw) == 1:
            orig_ok, _ = accept({k: Fr(1) for k in tw}, ax, sg, free, rngs, rb)
        else:
            ok1, _ = accept({k: w / cands[k]['absdet_I'][1] for k, w in tw.items()}, ax, sg, free, rngs, rb)
            ok2, _ = accept({k: w / cands[k]['absdet_I'][0] for k, w in tw.items()}, ax, sg, free, rngs, rb)
            orig_ok = ok1 and ok2
    except KeyError:
        orig_ok = 'candidate not in my own set'
    n_orig += orig_ok is True
    desc = ('%s' % {k: str(w) for k, w in got[0].items()}) if own_ok else '-'
    gs = ('%.3e' % float(got[1])) if own_ok else '-'
    say('  %s theta%s in %s theta%s in %s: my own verdict %s (weights %s, g ~ %s) / with the original weights %s'
        % (face, 'xyz'[free[0]], b['box'][1], 'xyz'[free[1]], b['box'][2], 'accepted' if own_ok else 'not accepted',
           desc, gs, orig_ok))
say('(iii) result: accepted by my own verdict %d / %d boxes (by 1 candidate %d), by the original weights (taking the normalisation of Phi_k as the formula of the paper) %d / %d'
    % (n_own, len(boxes), n_single, n_orig, len(boxes)))
say('  time %.1f s' % (time.time() - T0))

# ====================================================================== 7. consistency of the constants
say('== 6. (iv) consistency of the constants')
far = load('f6_cubindod_far.json')
Sbar = Fr(far['params']['Sbar'])
rho_ok = Fr(far['params']['RHO0']) == RHO0 == Fr(1, 4096)
say('far: rho0 =', far['params']['RHO0'], 'neighbourhood: rho0 =', loc['rho0'], 'paper: 1/4096 ->', rho_ok)
dS = sub(K.const(Sbar), S0)
say('sign of Sbar - C0 s0:', sgn(dS), ' value ~ %.4e' % num(dS, 200), '(paper Sec. 5.7: in the range 1.8e-18 to 1.0e-17)')
Tf = Fr(far['params']['T'])
say('T =', Tf, '(Appendix B: 65/64)', Tf == Fr(65, 64))
cg2 = add(phi2, one)
lhs = K.const((Sbar - Tf) ** 2 * 4)
T_ok = (Sbar - Tf) <= 0 or sgn(sub(cg2, lhs)) >= 0
say('range of translations (Sec. 3.3): Sbar - r_in|c_g| <= T (r_in = 1/2, |c_g|^2 = phi^2 + 1 on all 12 faces):', T_ok)
say('far numbers: evaluated %d, accepted %d, discarded %d, to local %d (table tab:equality: 33,811, 16,383, 524, 8)'
    % (far['evaluated'], far['A'], far['D'], far['L']))
DEN = 2 ** far['params']['DEN_exp']
kinds = {}
L_ok = True
nL = 0
with gzip.open(DIR + 'f6_cubindod_far.boxes.jsonl.gz', 'rt', encoding='utf8') as g:
    for line in g:
        r = json.loads(line)
        kinds[r['k']] = kinds.get(r['k'], 0) + 1
        if r['k'] == 'L':
            nL += 1
            L_ok &= r['c'] == 0 and all(abs(Fr(v, DEN)) <= RHO0 for v in r['lo'] + r['hi'])
say('kinds of leaves of the far record:', kinds, ' all %d L leaves have ||p||_inf <= rho0 in chart 0: %s' % (nL, L_ok))
sbar_r = Fr(far['d44']['sbar'])
say('far d44.sbar =', far['d44']['sbar'], ': sign of sbar - s0', sgn(sub(K.const(sbar_r), x)),
    ', Sbar >= C0*sbar:', sgn(sub(K.const(Sbar), mul(C0, K.const(sbar_r)))) >= 0)
sb = Fr(915543853, 10 ** 9)
sup = Fr('0.91554385317940027044')
enc_lo = sgn(sub(x, K.const(sb))) >= 0
enc_up = sgn(sub(K.const(sup), x)) > 0
say('lower end of the enclosure 915543853/10^9 <= s0:', enc_lo,
    ', s0 < s_up with 20 digits (0.91554385317940027044):', enc_up)
say('P(s0) = 0: the generator is s0 itself (f = P, one root in the interval by Sturm, no root above 0.9156 = the largest real root)')
say('the decimal of s0 agrees with 0.9155438531793994491... of the paper to 19 digits:', S0_DEC_OK)
s60 = Fr(pp_['s_60'])
s60_ok = sgn(sub(x, K.const(s60 - Fr(1, 10 ** 59)))) > 0 and sgn(sub(K.const(s60 + Fr(1, 10 ** 59)), x)) > 0
say('s_60 of poly.json and |s0 - s_60| < 1e-59:', s60_ok)
say('total time %.1f s' % (time.time() - T0))

# ====================================================================== 8. with a deliberately different target (control for "One check per case" in Sec. 5.7 of the paper)
say('== 7. control: shift the target to S0 +- 2^-100')
used = sorted({5, 6, 11, 13})
saved = {k: (cands[k]['Phi'], cands[k]['Phi_I']) for k in used}
CTRL = {}
for lab, dlt in (('S0 + 2^-100', Fr(1, 2 ** 100)), ('S0 - 2^-100', Fr(-1, 2 ** 100))):
    TH = add(S0, K.const(dlt))
    for k in used:
        build(cands[k])
        cands[k]['Phi_I'] = ival_poly(cands[k]['Phi'])
    nacc = 0
    for face, b in boxes:
        ax = FACE_AX[face[0]]
        sg = 1 if face[2] == '+' else -1
        free = [i for i in range(3) if i != ax]
        rngs = [(Fr(b['box'][1][0]), Fr(b['box'][1][1])), (Fr(b['box'][2][0]), Fr(b['box'][2][1]))]
        rb = Fr(b['box'][0])
        ok_any = False
        for k in used:
            ok, _ = accept({k: Fr(1)}, ax, sg, free, rngs, rb)
            ok_any |= ok
        if not ok_any:
            tw = {key2k[their[int(kk)]]: Fr(w) for kk, w in b['w'].items()}
            if len(tw) > 1:
                ok1, _ = accept({k: w / cands[k]['absdet_I'][1] for k, w in tw.items()}, ax, sg, free, rngs, rb)
                ok2, _ = accept({k: w / cands[k]['absdet_I'][0] for k, w in tw.items()}, ax, sg, free, rngs, rb)
                ok_any = ok1 and ok2
        nacc += ok_any
    say('  target %s: signs of e_k %s, accepted %d / 24' % (lab, [sgn(cands[k]['Phi'].get(Z3, zero)) for k in used], nacc))
    CTRL[lab] = (nacc, len(boxes))
for k in used:
    cands[k]['Phi'], cands[k]['Phi_I'] = saved[k]
TH = S0
try:
    import psutil
    say('peak working memory: %.0f MB' % (psutil.Process().memory_info().peak_wset / 2 ** 20))
except Exception as ex:  # noqa: BLE001
    say('no memory measurement:', ex)
say('total time %.1f s' % (time.time() - T0))

# ====================================================================== final verdict (added in v1.1.0, see verdict.py)
RES = dict(dec=S0_DEC_OK, pst=pst_ok, ratio=ratio_ok, mism=mism, ez_match=ez_match,
           n_cands=len(cands), n_zero=sum(1 for c in cands if c['e_sign'] == 0),
           cover=cover_ok, n_boxes=len(boxes), n_own=n_own, n_orig=n_orig,
           rho=rho_ok, dS_sign=sgn(dS), T=(Tf == Fr(65, 64)), T_range=T_ok,
           far=(far['evaluated'], far['A'], far['D'], far['L']), kinds=kinds, Lleaves=L_ok, nL=nL,
           enc_lo=enc_lo, enc_up=enc_up, s60=s60_ok, ctrl=CTRL)
