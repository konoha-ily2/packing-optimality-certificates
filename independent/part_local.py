import os
"""Continuation of cubindod_check.py: coordinates of the neighbourhood, candidates, e_k, the 24 boxes, constants. Loaded by exec into the same namespace."""
from math import isqrt


def num(u, bits=80):
    """Number for display (lower end of the interval). Not used in decisions."""
    return float(K.interval(u, Fr(1, 2 ** bits))[0])


# ====================================================================== 3. coordinates of the neighbourhood: R-hat and p*
say('== 3. coordinates of the neighbourhood (R-hat and p*)')
# Paper: R-hat is a quaternion with rational entries of denominator 2^70 (Appendix B). The value is neither in the paper nor in the f6 JSON,
# so I make it here myself: normalise the optimal quaternion (1,a,b,c), multiply by 2^70 and round to the nearest integers (only a proposal).
PREC = 2 ** 300
qv = [K.interval(u, Fr(1, 2 ** 320)) for u in q_star]
qmid = [(l + h) / 2 for l, h in qv]
nrm2 = sum(c * c for c in qmid)
nrm = Fr(isqrt(int(nrm2 * PREC * PREC)), PREC)
QH = [round(c / nrm * 2 ** 70) for c in qmid]
if os.environ.get('P1KC_RHAT'):   # P1kc: replace by the q-hat (denominator 2^70) of d44_rhat.json of the certificates repository
    import json as _j
    _rh = _j.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', 'd44_rhat.json'), encoding='utf8'))['cubindod']
    assert _rh['q_den_exp'] == 70
    QH = [int(c) for c in _rh['q_num']]
    print('P1kc: R-hat uses q_num of d44_rhat.json. Difference from my own rounding (units of 2^-70):', [a - b for a, b in zip(QH, [round(c / nrm * 2 ** 70) for c in qmid])], [a + b for a, b in zip(QH, [round(c / nrm * 2 ** 70) for c in qmid])])
hq = sum(c * c for c in QH)
say('q̂ = (', ', '.join(str(c) for c in QH), ') / 2^70')
qh = [K.const(c) for c in QH]
Rh = qmat(qh)                                            # = h * R-hat (integers)
VH = [[scal(u, Fr(1, hq)) for u in mv(Rh, v)] for v in CUBE_V]
NH = [scal(u, Fr(1, hq)) for u in mv(Rh, CUBE_F[SEP_F][0])]
D0 = K.const(half)


def qmul(p, q):
    w1, x1, y1, z1 = p
    w2, x2, y2, z2 = q
    return [sub(sub(sub(mul(w1, w2), mul(x1, x2)), mul(y1, y2)), mul(z1, z2)),
            add(add(mul(w1, x2), mul(x1, w2)), sub(mul(y1, z2), mul(z1, y2))),
            add(add(mul(w1, y2), mul(y1, w2)), sub(mul(z1, x2), mul(x1, z2))),
            add(add(mul(w1, z2), mul(z1, w2)), sub(mul(x1, y2), mul(y1, x2)))]


# (1,p*) ~ q* (x) conj(q-hat): R(1,p) R-hat = R* (from Sec. 3.2 of the paper, "replace the solid by R*K")
qconj = [qh[0], neg(qh[1]), neg(qh[2]), neg(qh[3])]
WU = qmul(q_star, qconj)
W, U = WU[0], WU[1:]
sW = sgn(W)
say('sign of W = (q* (x) conj q-hat)_0:', sW)
pst_ok = True
for i in range(3):
    s1 = sgn(sub(scal(W, Fr(sW, 2 ** 60)), U[i]))
    s2 = sgn(add(scal(W, Fr(sW, 2 ** 60)), U[i]))
    pst_ok &= (s1 > 0 and s2 > 0)
say('||p*||_inf < 2^-60:', pst_ok, '  p* ~', ['%.3e' % (num(U[i], 300) / num(W)) for i in range(3)])
chk = qmul(WU, qh)
ratio_ok = all(K.is_zero(sub(mul(chk[i], q_star[0]), mul(chk[0], q_star[i]))) for i in range(4))
say('(W,U) (x) q-hat ~ q* (exact):', ratio_ok)
say('  time %.1f s' % (time.time() - T0))


# ====================================================================== 4. polynomial in d (3 variables, coefficients in K)
def padd(A, B):
    C = dict(A)
    for m, v in B.items():
        C[m] = add(C[m], v) if m in C else v
    return C


def pscal(A, c):
    return {m: mul(v, c) for m, v in A.items()}


def pmul(A, B):
    C = {}
    for m1, v1 in A.items():
        for m2, v2 in B.items():
            m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
            p = mul(v1, v2)
            C[m] = add(C[m], p) if m in C else p
    return C


Z3 = (0, 0, 0)
E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
Qd = [{Z3: W}] + [{Z3: U[i], E3[i]: W} for i in range(3)]
QQ = {}
for i in range(4):
    for j in range(i, 4):
        QQ[(i, j)] = pmul(Qd[i], Qd[j])


def qq(i, j):
    return QQ[(min(i, j), max(i, j))]


def lin(terms):
    out = {}
    for c, P_ in terms:
        out = padd(out, {m: scal(v, c) for m, v in P_.items()})
    return out


RQ = [[lin([(1, qq(0, 0)), (1, qq(1, 1)), (-1, qq(2, 2)), (-1, qq(3, 3))]),
       lin([(2, qq(1, 2)), (-2, qq(0, 3))]), lin([(2, qq(1, 3)), (2, qq(0, 2))])],
      [lin([(2, qq(1, 2)), (2, qq(0, 3))]),
       lin([(1, qq(0, 0)), (-1, qq(1, 1)), (1, qq(2, 2)), (-1, qq(3, 3))]),
       lin([(2, qq(2, 3)), (-2, qq(0, 1))])],
      [lin([(2, qq(1, 3)), (-2, qq(0, 2))]), lin([(2, qq(2, 3)), (2, qq(0, 1))]),
       lin([(1, qq(0, 0)), (-1, qq(1, 1)), (-1, qq(2, 2)), (1, qq(3, 3))])]]
NQ = lin([(1, qq(i, i)) for i in range(4)])
NQ2 = pmul(NQ, NQ)


def form(u, v):
    """u^T R(Q) v."""
    out = {}
    for a in range(3):
        for b in range(3):
            c = mul(u[a], v[b])
            if not K.is_zero(c):
                out = padd(out, pscal(RQ[a][b], c))
    return out


def det3(M):
    return add(add(mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1]))),
                   mul(M[0][1], sub(mul(M[1][2], M[2][0]), mul(M[1][0], M[2][2])))),
               mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0]))))


def adj3(M):
    c = lambda i, j: sub(mul(M[(i + 1) % 3][(j + 1) % 3], M[(i + 2) % 3][(j + 2) % 3]),
                         mul(M[(i + 1) % 3][(j + 2) % 3], M[(i + 2) % 3][(j + 1) % 3]))
    return [[c(j, i) for j in range(3)] for i in range(3)]


# ====================================================================== 5. candidates and e_k
say('== 4. (ii) candidates and the value e_k of order 0')
slack = {}
for g, cg in enumerate(DOD_N):
    for vi, v in enumerate(CUBE_V):
        val = sub(mul(Nq, S0), add(dot(cg, mv(Rq, v)), mul(Nq, dot(cg, t_star))))
        slack[(g, vi)] = num(val) / num(Nq)
fmin = {g: min(slack[(g, vi)] for vi in range(8)) for g in range(12)}
say('smallest margin per face (numerical):', {g: '%.4f' % fmin[g] for g in range(12)})
DELTA = float(globals().get('DELTA_OVERRIDE', 0.05))
FACES = [g for g in range(12) if fmin[g] < DELTA]
say('faces with margin < %.3f:' % DELTA, FACES)
VCH = {g: [vi for vi in range(8) if slack[(g, vi)] < fmin[g] + DELTA] for g in FACES}
say('candidate vertices of each face (margin within the minimum + %.3f):' % DELTA, VCH)

cands = []
for J in itertools.combinations(FACES, 3):
    M = [[DOD_N[j][r] for j in J] for r in range(3)]        # the columns are c_j
    dM = det3(M)
    sd = sgn(dM)
    if sd == 0:
        continue
    adjM = adj3(M)
    for alpha in itertools.product(*[VCH[j] for j in J]):
        cands.append(dict(J=J, alpha=alpha, M=M, adj=adjM, sdet=sd, det=dM))
say('number of candidates:', len(cands))
TH = S0


def build(c):
    """Phi'_k(d) = sum A'_j X_j - Theta N sum A' + |det| D0 N^2,  A' = -sgn(det) adj(M) R(Q) n-hat.
    Phi'_k = |det M| W^4 Phi_k (Phi_k of the paper, p = p* + d),  A' = |det M| W^2 A."""
    J, alpha = c['J'], c['alpha']
    sd = c['sdet']
    adjM = c['adj']
    Rn = []
    for a in range(3):
        out = {}
        for b in range(3):
            if not K.is_zero(NH[b]):
                out = padd(out, pscal(RQ[a][b], NH[b]))
        Rn.append(out)
    A = []
    for jj in range(3):
        out = {}
        for a in range(3):
            co = scal(adjM[jj][a], -sd)
            if not K.is_zero(co):
                out = padd(out, pscal(Rn[a], co))
        A.append(out)
    Phi = {}
    sumA = {}
    for jj, j in enumerate(J):
        X = form(DOD_N[j], VH[alpha[jj]])
        Phi = padd(Phi, pmul(A[jj], X))
        sumA = padd(sumA, A[jj])
    Phi = padd(Phi, pscal(pmul(NQ, sumA), neg(TH)))
    Phi = padd(Phi, pscal(NQ2, mul(scal(c['det'], sd), D0)))
    c['A'] = A
    c['Phi'] = Phi


tb = time.time()
for k, c in enumerate(cands):
    build(c)
say('expansion of Phi\'_k (exact): %.1f s' % (time.time() - tb))
CT = set(contacts)
for k, c in enumerate(cands):
    c['e_sign'] = sgn(c['Phi'].get(Z3, zero))
    c['A0_sign'] = [sgn(Aj.get(Z3, zero)) for Aj in c['A']]
    c['contact'] = all((c['alpha'][i], c['J'][i]) in CT for i in range(3))
say('e_k = 0 (exact): %d, e_k > 0: %d, e_k < 0: %d'
    % (sum(1 for c in cands if c['e_sign'] == 0), sum(1 for c in cands if c['e_sign'] > 0),
       sum(1 for c in cands if c['e_sign'] < 0)))
for k, c in enumerate(cands):
    say('  candidate %2d  J=%s alpha=%s  sign of e %+d  sign of A(p*) %s  contact only %s'
        % (k, list(c['J']), list(c['alpha']), c['e_sign'], c['A0_sign'], c['contact']))
mism = [k for k, c in enumerate(cands) if c['contact'] != (c['e_sign'] == 0)]
say('exception to "all 3 vertices are contacts" <=> "e_k = 0":', mism)
say('  time %.1f s' % (time.time() - T0))
