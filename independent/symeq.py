import os
"""P1k step 2: independent check of the equality s* = s0 for the quadratic cases with a symmetric container (dodindod, octinoct, icoinico).

Written only from the paper paper/p1/p1.tex (Sec. 2.1, 3.1-3.3, 4.1, 5.6-5.7, Appendix A) and the data JSON files of the certificates.
The existing checking code was not read. python-flint, mpmath and sympy are not used. The model is cubindod_check.py of step 1a (our own).

  (i)   upper bound: the equality configuration lies exactly inside the container (every inequality is 0 or negative), number of contacts, separating plane
  (ii)  the value e_k of order 0 is exactly 0 as an element of L, or has a sign
  (iii) boxes of the neighbourhood of Lemma Q (the quadratic-case term of Sec. 5.7: w = sum lambda_j w*(j) + delta, e + g rho + h rho^2 >= 0)
  (iv)  consistency of the constants (rho0, Sbar > C0 s0, T, P(s0) = 0, decimal expansion of s0, L leaves of the far record)

The per-case scripts (dodindod_check.py etc.) build CFG and call run(CFG).
"""
import gzip
import itertools
import json
import time
from fractions import Fraction as Fr
from math import isqrt, comb

from lfield import KX, LX, root_count, fast_levels


def IDENT(a):
    return a

DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates') + os.sep
LOG = []
T0 = time.time()


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


def load(name):
    with open(DIR + name, encoding='utf8') as fh:
        return json.load(fh)


# ====================================================================== small arithmetic in Q(sqrt5) (used for the inverse of the matrix of container normals)
class Q5:
    """a + b*sqrt5 (a, b are Fractions)."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(s, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __neg__(s):
        return Q5(-s.a, -s.b)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, Q5) else Q5(o)))

    def __mul__(s, o):
        o = o if isinstance(o, Q5) else Q5(o)
        return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)

    __rmul__ = __mul__

    def inv(s):
        n = s.a * s.a - 5 * s.b * s.b
        assert n != 0
        return Q5(s.a / n, -s.b / n)

    def iszero(s):
        return s.a == 0 and s.b == 0


PHI5 = Q5(Fr(1, 2), Fr(1, 2))


def det3q(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            + M[0][1] * (M[1][2] * M[2][0] - M[1][0] * M[2][2])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def adj3q(M):
    c = lambda i, j: (M[(i + 1) % 3][(j + 1) % 3] * M[(i + 2) % 3][(j + 2) % 3]
                      - M[(i + 1) % 3][(j + 2) % 3] * M[(i + 2) % 3][(j + 1) % 3])
    return [[c(j, i) for j in range(3)] for i in range(3)]


# ====================================================================== solids (paper Sec. 2.1)
def solid(kind):
    """Returns: (list of vertices, list of face normals, face value C0, number of vertices per face). Coordinates are in Q5,
    only the vertices of the octahedron are ('r2', q) (meaning q*sqrt2)."""
    h = Fr(1, 2)
    if kind == 'dod':
        V = [[PHI5 * (s1 * h), PHI5 * (s2 * h), PHI5 * (s3 * h)]
             for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
        for s1 in (1, -1):
            for s2 in (1, -1):
                v = [Q5(0), Q5(s1 * h), PHI5 * PHI5 * (s2 * h)]
                for k in range(3):
                    V.append([v[(i - k) % 3] for i in range(3)])
        N = []
        for s1 in (1, -1):
            for s2 in (1, -1):
                v = [Q5(0), PHI5 * s1, Q5(s2)]
                for k in range(3):
                    N.append([v[(i - k) % 3] for i in range(3)])
        return V, N, PHI5 * PHI5 * PHI5 * h, 5
    if kind == 'ico':
        V = []
        for s1 in (1, -1):
            for s2 in (1, -1):
                v = [Q5(0), Q5(s1 * h), PHI5 * (s2 * h)]
                for k in range(3):
                    V.append([v[(i - k) % 3] for i in range(3)])
        N = [[Q5(s1), Q5(s2), Q5(s3)] for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
        for s1 in (1, -1):
            for s2 in (1, -1):
                v = [Q5(0), PHI5 * s1, (PHI5 - 1) * s2]
                for k in range(3):
                    N.append([v[(i - k) % 3] for i in range(3)])
        return V, N, PHI5 * PHI5 * h, 3
    if kind == 'oct':
        V = []
        for k in range(3):
            for s in (1, -1):
                v = [Q5(0), Q5(0), Q5(0)]
                v[k] = ('r2', Fr(s, 2))
                V.append(v)
        N = [[Q5(s1), Q5(s2), Q5(s3)] for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
        return V, N, ('r2', Fr(1, 2)), 3
    raise ValueError(kind)


# ====================================================================== main body
def run(CFG):
    global T0
    T0 = time.time()
    name = CFG['name']
    say('=' * 70)
    say('P1k step 2: independent check of the equality s* = s0 for %s' % name)

    # ------------------------------------------------------------------ 0. P and the generator
    say('== 0. polynomial P and generator s0')
    pj = load(CFG['poly'])
    P = [int(c) for c in pj['coeffs_low_to_high']]
    say('deg P =', len(P) - 1, ' leading coefficient =', P[-1], ' max number of digits of a coefficient =', max(len(str(abs(c))) for c in P))
    I_LO, I_HI = CFG['interval']
    n_real, n_in, n_above = root_count(P, I_LO, I_HI)
    say('Sturm: number of real roots = %d, roots in [%s, %s] = %d, roots above it = %d (paper: %s)'
        % (n_real, float(I_LO), float(I_HI), n_in, n_above, CFG['paper_roots']))
    assert n_in == 1
    K = KX(P, I_LO, I_HI)
    if CFG.get('fast_levels'):
        tb = time.time()
        Pb = fast_levels(K)
        say('interval of the generator: refined to about 2^-%d by Newton (integers only), and it was checked exactly that the sign of P changes on both sides: %.1f s'
            % (Pb, time.time() - tb))
    for _ in range(420):
        K.F.refine()
    lo, hi = K.F.levels[-1]
    lo, hi = lo / K.l, hi / K.l
    dl = Fr(CFG['paper_dec'])
    dec_ok = (0 <= lo - dl) and (hi - dl < Fr(1, 10 ** 19))
    say('s0 in [%.22f, ..] (width %.1e). Agrees with the decimal %s... of the paper to 19 digits: %s'
        % (float(lo), float(hi - lo), CFG['paper_dec'], dec_ok))
    s60 = Fr(pj['s_60'])
    say('difference from s_60 of poly.json < 1e-59:', abs(lo - s60) < Fr(1, 10 ** 59) and abs(hi - s60) < Fr(1, 10 ** 59))

    fld = load(CFG['field'])
    if CFG.get('make_L'):
        L = CFG['make_L'](K, fld)
    elif CFG.get('D_const') is not None:
        D = K.const(CFG['D_const'])
        if 'D' in fld:
            Dj = K.from_json(fld['D'])
            say('D (JSON) and', CFG['D_const'], 'agree exactly:', K.is_zero(K.sub(D, Dj)))
            assert K.is_zero(K.sub(D, Dj))
    else:
        D = CFG['get_D'](K, fld) if CFG.get('get_D') else K.from_json(fld['D'])
    if not CFG.get('make_L'):
        L = LX(K, D)
    RB = 2 ** 700

    def ivr(I):
        """Round outward to the grid of 2^-700."""
        lo_, hi_ = I
        return (Fr((lo_.numerator * RB) // lo_.denominator, RB), Fr(-((-hi_.numerator * RB) // hi_.denominator), RB))

    def cv_iv(a):
        """Element of L -> rational interval (relative width about 2^-600, outward)."""
        if L.is_zero(a):
            return (Fr(0), Fr(0))
        I = L.ival(a, Fr(1, 2 ** 64))
        mag = max(abs(I[0]), abs(I[1]), Fr(1, 2 ** 64))
        bits = 600 + max(0, -int(mag.numerator.bit_length() - mag.denominator.bit_length()))
        return ivr(L.ival(a, Fr(1, 2 ** bits)))

    add, sub, mul, neg, scal, sgn = L.add, L.sub, L.mul, L.neg, L.scal, L.sign
    zero, one = L.zero, L.one
    x = L.xel() if hasattr(L, 'xel') else L.k(K.x())

    r5 = CFG['get_r5'](K, L, fld) if CFG.get('get_r5') else None
    if r5 is not None:
        assert sgn(sub(mul(r5, r5), L.const(5))) == 0 and sgn(r5) == 1
        say('sqrt5 in L: r5^2 = 5 (exact), r5 > 0')

    def q5(c):
        if isinstance(c, tuple):            # ('r2', q): q*sqrt2 (y = sqrt2 in octinoct)
            return scal(L.y(), c[1])
        if c.b == 0:
            return L.const(c.a)
        return add(L.const(c.a), scal(r5, c.b))

    # ------------------------------------------------------------------ 1. solids
    say('== 1. solids (from the vertices of Sec. 2.1 of the paper)')
    V5, N5, OFF5, nper = solid(CFG['kind'])
    VV = [[q5(c) for c in v] for v in V5]
    NN = [[q5(c) for c in n] for n in N5]
    C0 = q5(OFF5)
    for n in NN:
        vals = [sgn(sub(add(add(mul(n[0], v[0]), mul(n[1], v[1])), mul(n[2], v[2])), C0)) for v in VV]
        assert max(vals) == 0 and vals.count(0) == nper, 'check of the faces failed'
    say('%s: %d vertices, %d faces, on each face max = C0 is attained at exactly %d vertices (C0 ~ %.6f). Container sC = {c_g.x <= C0 s}, face value of the piece D_f = C0'
        % (CFG['kind'], len(VV), len(NN), nper, L.num(C0)))
    S0 = mul(C0, x)

    def dot(u, v):
        r = zero
        for p_, q_ in zip(u, v):
            r = add(r, mul(p_, q_))
        return r

    def mv(M, v):
        return [dot(row, v) for row in M]

    def qmat(q):
        w, x1, y1, z1 = q
        ww, xx, yy, zz = mul(w, w), mul(x1, x1), mul(y1, y1), mul(z1, z1)
        xy, xz, yz = mul(x1, y1), mul(x1, z1), mul(y1, z1)
        wx, wy, wz = mul(w, x1), mul(w, y1), mul(w, z1)
        t2 = lambda u: scal(u, 2)
        return [[sub(add(ww, xx), add(yy, zz)), t2(sub(xy, wz)), t2(add(xz, wy))],
                [t2(add(xy, wz)), sub(add(ww, yy), add(xx, zz)), t2(sub(yz, wx))],
                [t2(sub(xz, wy)), t2(add(yz, wx)), sub(add(ww, zz), add(xx, yy))]]

    def qmul(p_, q_):
        w1, x1, y1, z1 = p_
        w2, x2, y2, z2 = q_
        return [sub(sub(sub(mul(w1, w2), mul(x1, x2)), mul(y1, y2)), mul(z1, z2)),
                add(add(mul(w1, x2), mul(x1, w2)), sub(mul(y1, z2), mul(z1, y2))),
                add(add(mul(w1, y2), mul(y1, w2)), sub(mul(z1, x2), mul(x1, z2))),
                add(add(mul(w1, z2), mul(z1, w2)), sub(mul(x1, y2), mul(y1, x2)))]

    # ------------------------------------------------------------------ 2. upper bound
    say('== 2. (i) upper bound: the equality configuration')
    q_star, t_opts = CFG['get_config'](K, L, fld)
    Rq = qmat(q_star)
    Nq = dot(q_star, q_star)
    nV, nF = len(VV), len(NN)

    MODE_IV = CFG.get('interval_mode', False)

    def imul(I, J):
        pr = (I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])
        return (min(pr), max(pr))

    def iadd(I, J):
        return (I[0] + J[0], I[1] + J[1])

    def iscal(I, q):
        q = Fr(q)
        return (I[0] * q, I[1] * q) if q >= 0 else (I[1] * q, I[0] * q)

    def isgn(I):
        return 1 if I[0] > 0 else (-1 if I[1] < 0 else None)

    def rows_for_iv(t, m):
        """Look at the sign first by intervals, and compute exactly only the rows that contain 0. The values are the same as in rows_for."""
        IRq = [[cv_iv(e) for e in row] for row in Rq]
        INq, Im, IS0 = cv_iv(Nq), cv_iv(m), cv_iv(S0)
        Im2 = imul(Im, Im)
        It = [cv_iv(u) for u in t]
        Icg = [[cv_iv(e) for e in cg] for cg in NN]
        Iv = [[cv_iv(e) for e in v] for v in VV]
        IRv = [[__import__('functools').reduce(iadd, [imul(IRq[a][b], Iv[vi][b]) for b in range(3)]) for a in range(3)]
               for vi in range(nV)]
        Ict = [__import__('functools').reduce(iadd, [imul(Icg[g][a], It[a]) for a in range(3)]) for g in range(nF)]
        out = []
        n_exact = 0
        Rv_ex = {}
        sgn_m = sgn(m)
        for piece in (1, -1):
            for vi in range(nV):
                for gi in range(nF):
                    IX = __import__('functools').reduce(iadd, [imul(Icg[gi][a], IRv[vi][a]) for a in range(3)])
                    Ival = iadd(iscal(iadd(imul(Im2, IX), imul(imul(INq, Im), Ict[gi])), piece), iscal(imul(imul(INq, Im2), IS0), -1))
                    sg_ = isgn(Ival)
                    if sg_ is None:
                        n_exact += 1
                        if vi not in Rv_ex:
                            Rv_ex[vi] = mv(Rq, VV[vi])
                        # value / m (the sign of m is multiplied afterwards): piece (m X + N Y) - N m S0
                        val = sub(scal(add(mul(m, dot(NN[gi], Rv_ex[vi])), mul(Nq, dot(NN[gi], t))), piece),
                                  mul(mul(Nq, m), S0))
                        sg_ = sgn(val) * sgn_m
                    out.append((piece, vi, gi, sg_))
        say('  (rows whose sign was not fixed by intervals and were computed exactly: %d)' % n_exact)
        return out, dict(IRq=IRq, INq=INq, Im=Im, It=It, Icg=Icg, IRv=IRv, Ict=Ict)

    def rows_for(t, m):
        """Translation t = T/m (m is an element of L, nonzero). The sign of N m^2 (c.x - S0) = m^2 (c.Rv) +- N m (c.T) - N m^2 S0."""
        out = []
        Rv = [mv(Rq, v) for v in VV]
        ct = [dot(cg, t) for cg in NN]
        m2 = mul(m, m)
        Nm = mul(Nq, m)
        Nm2S = mul(mul(Nq, m2), S0)
        for piece in (1, -1):
            for vi in range(nV):
                for gi, cg in enumerate(NN):
                    val = sub(scal(add(mul(m2, dot(cg, Rv[vi])), mul(Nm, ct[gi])), piece), Nm2S)
                    out.append((piece, vi, gi, sgn(val)))
        return out

    best = None
    for opt in t_opts:
        lab, t = opt[0], opt[1]
        m_t = opt[2] if len(opt) > 2 else one
        assert sgn(m_t) != 0
        if MODE_IV:
            rr, IVD_t = rows_for_iv(t, m_t)
        else:
            rr, IVD_t = rows_for(t, m_t), None
        nz = sum(1 for r in rr if r[3] == 0)
        npos = sum(1 for r in rr if r[3] > 0)
        nneg = sum(1 for r in rr if r[3] < 0)
        say('  %s: %d inequalities (2 pieces x %d vertices x %d faces), zero = %d, negative = %d, positive = %d' % (lab, len(rr), nV, nF, nz, nneg, npos))
        if npos == 0 and best is None:
            best = (lab, t, rr, m_t, IVD_t)
    assert best is not None, 'no translation that fits in the container was found'
    lab, t_star, rr, m_t, IVD = best
    say('translation taken:', lab)
    contacts = sorted(set((r[2], r[1]) for r in rr if r[3] == 0 and r[0] == 1))
    say('contacts (face of the container, vertex of K\'):', contacts, ' number =', len(contacts))
    act_json = sorted(tuple(a) for a in fld['checks']['active']) if 'checks' in fld else None
    say('checks.active of the field:', act_json, ' -> same as my own contacts:', act_json == contacts)
    sep = []
    for fi, n in enumerate(NN):
        if MODE_IV:
            IRn = [__import__('functools').reduce(iadd, [imul(IVD['IRq'][a][b], IVD['Icg'][fi][b]) for b in range(3)]) for a in range(3)]
            IRnT = __import__('functools').reduce(iadd, [imul(IRn[a], IVD['It'][a]) for a in range(3)])
            Iv_ = iadd(imul(IVD['Im'], IRnT), imul(imul(IVD['INq'], imul(IVD['Im'], IVD['Im'])), cv_iv(C0)))
            sg_ = isgn(Iv_)
            if sg_ is not None:
                sep.append(sg_)
                continue
        sep.append(sgn(add(mul(m_t, dot(mv(Rq, n), t_star)), mul(Nq, mul(mul(m_t, m_t), C0)))))
    SEP_F = [i for i, s_ in enumerate(sep) if s_ == 0]
    say('signs of the separating rows N((R n_f).t + D_f): face with 0 =', SEP_F, ', positive =', sum(1 for s_ in sep if s_ > 0), ', negative =',
        sum(1 for s_ in sep if s_ < 0))
    assert len(SEP_F) >= 1 and min(sep) >= 0
    SEP_F = SEP_F[0]
    m_sep = mv(Rq, NN[SEP_F])
    sv = []
    for vi, v in enumerate(VV):
        if MODE_IV:
            IRn = [__import__('functools').reduce(iadd, [imul(IVD['IRq'][a][b], IVD['Icg'][SEP_F][b]) for b in range(3)]) for a in range(3)]
            Ia = __import__('functools').reduce(iadd, [imul(IRn[a], IVD['IRv'][vi][a]) for a in range(3)])
            Ib = __import__('functools').reduce(iadd, [imul(IRn[a], IVD['It'][a]) for a in range(3)])
            Iv_ = iadd(imul(imul(IVD['Im'], IVD['Im']), Ia), imul(imul(IVD['INq'], IVD['Im']), Ib))
            sg_ = isgn(Iv_)
            if sg_ is not None:
                sv.append(sg_)
                continue
        sv.append(sgn(add(mul(mul(m_t, m_t), dot(m_sep, mv(Rq, v))), mul(mul(Nq, m_t), dot(m_sep, t_star)))))
    assert max(sv) <= 0
    say('separating face n0 = face %d of the piece (normal ~ %s): the vertices of K\' lie on the <= 0 side of that plane (-K\' is the reverse) -> s* <= s0'
        % (SEP_F, ['%.4f' % L.num(c) for c in NN[SEP_F]]))
    chkj = fld.get('checks', {})
    UP = dict(zero=sum(1 for r in rr if r[3] == 0), neg=sum(1 for r in rr if r[3] < 0),
              contacts=len(contacts), faces=sorted(set(g for g, _ in contacts)), sep=SEP_F,
              json_match=(act_json == contacts), rows_zero_json=chkj.get('rows_zero'),
              rows_neg_json=chkj.get('rows_neg'), t=lab)
    say('(i) result: zero = %d, negative = %d (per piece zero = %d, negative = %d, rows_zero %s and rows_neg %s of the field), faces touched %s'
        % (UP['zero'], UP['neg'], UP['zero'] // 2, UP['neg'] // 2, UP['rows_zero_json'], UP['rows_neg_json'], UP['faces']))
    say('  time %.1f s' % (time.time() - T0))

    # ------------------------------------------------------------------ 3. R-hat and p*
    say('== 3. coordinates of the neighbourhood (R-hat and p*)')
    PREC = 2 ** 300
    qv = [L.ival(u, Fr(1, 2 ** 320)) for u in q_star]
    qmid = [(l_ + h_) / 2 for l_, h_ in qv]
    nrm2 = sum(c * c for c in qmid)
    nrm = Fr(isqrt(int(nrm2 * PREC * PREC)), PREC)
    QH = [round(c / nrm * 2 ** 70) for c in qmid]
    if os.environ.get('P1KC_RHAT'):   # P1kc: replace by the q-hat (denominator 2^70) of d44_rhat.json of the certificates repository
        import json as _j
        _rh = _j.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', 'd44_rhat.json'), encoding='utf8'))[CFG['name']]
        assert _rh['q_den_exp'] == 70
        QH = [int(c) for c in _rh['q_num']]
        print('P1kc: R-hat uses q_num of d44_rhat.json. Difference from my own rounding (units of 2^-70):', [a - b for a, b in zip(QH, [round(c / nrm * 2 ** 70) for c in qmid])], [a + b for a, b in zip(QH, [round(c / nrm * 2 ** 70) for c in qmid])])
    hq = sum(c * c for c in QH)
    say('my own q-hat = (', ', '.join(str(c) for c in QH), ') / 2^70 (a proposal obtained by rounding q*/|q*|. The R-hat of the paper is in certificates/d44_rhat.json and was not read)')
    qh = [L.const(c) for c in QH]
    Rh = qmat(qh)
    VH = [[scal(u, Fr(1, hq)) for u in mv(Rh, v)] for v in VV]
    NH = [scal(u, Fr(1, hq)) for u in mv(Rh, NN[SEP_F])]
    D0 = C0
    qconj = [qh[0], neg(qh[1]), neg(qh[2]), neg(qh[3])]
    WU = qmul(q_star, qconj)
    W, U = WU[0], WU[1:]
    sW = sgn(W)
    pst_ok = True
    for i in range(3):
        pst_ok &= sgn(sub(scal(W, Fr(sW, 2 ** 60)), U[i])) > 0 and sgn(add(scal(W, Fr(sW, 2 ** 60)), U[i])) > 0
    say('||p*||_inf < 2^-60:', pst_ok, '  p* ~', ['%.3e' % (L.num(U[i], 300) / L.num(W)) for i in range(3)])
    chk = qmul(WU, qh)
    ratio_ok = all(sgn(sub(mul(chk[i], q_star[0]), mul(chk[0], q_star[i]))) == 0 for i in range(4))
    say('(W,U) (x) q-hat ~ q* (exact):', ratio_ok)
    assert pst_ok and ratio_ok

    # ------------------------------------------------------------------ 4. polynomial in d
    Z3 = (0, 0, 0)
    E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    def mk_ring(kind):
        if kind == 'iv':
            def a_(x, y):
                return (x[0] + y[0], x[1] + y[1])

            def m_(x, y):
                pr = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
                return ivr((min(pr), max(pr)))

            def s_(x, q):
                q = Fr(q)
                return (x[0] * q, x[1] * q) if q >= 0 else (x[1] * q, x[0] * q)

            z_ = lambda x: x[0] == 0 and x[1] == 0
            n_ = lambda x: (-x[1], -x[0])
            trunc = None
        else:
            a_, m_, s_, z_, n_ = add, mul, scal, L.is_zero, neg
            trunc = 1 if kind == 'trunc' else None

        def padd(A, B):
            C = dict(A)
            for m, v in B.items():
                C[m] = a_(C[m], v) if m in C else v
            return C

        def pscal(A, c):
            return {m: m_(v, c) for m, v in A.items()}

        def pmul(A, B):
            C = {}
            for m1, v1 in A.items():
                for m2, v2 in B.items():
                    m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
                    if trunc is not None and sum(m) > trunc:
                        continue
                    p_ = m_(v1, v2)
                    C[m] = a_(C[m], p_) if m in C else p_
            return C

        def lin(terms):
            out = {}
            for c, P_ in terms:
                out = padd(out, {m: s_(v, c) for m, v in P_.items()})
            return out
        return dict(padd=padd, pscal=pscal, pmul=pmul, lin=lin, z=z_, neg=n_)

    _EX = mk_ring('exact')
    padd, pscal, pmul = _EX['padd'], _EX['pscal'], _EX['pmul']

    def polys(Rg, cv):
        """Return a function that builds the polynomials of the candidates in the ring Rg (exact / cut at order 1 / interval). cv maps an element of L to an element of that ring."""
        padd, pscal, pmul, lin, isz, ng = Rg['padd'], Rg['pscal'], Rg['pmul'], Rg['lin'], Rg['z'], Rg['neg']
        Wc = cv(W)
        Uc = [cv(u) for u in U]
        Qd = [{Z3: Wc}] + [{Z3: Uc[i], E3[i]: Wc} for i in range(3)]
        QQ = {}
        for i in range(4):
            for j in range(i, 4):
                QQ[(i, j)] = pmul(Qd[i], Qd[j])
        qq = lambda i, j: QQ[(min(i, j), max(i, j))]
        RQ = [[lin([(1, qq(0, 0)), (1, qq(1, 1)), (-1, qq(2, 2)), (-1, qq(3, 3))]),
               lin([(2, qq(1, 2)), (-2, qq(0, 3))]), lin([(2, qq(1, 3)), (2, qq(0, 2))])],
              [lin([(2, qq(1, 2)), (2, qq(0, 3))]),
               lin([(1, qq(0, 0)), (-1, qq(1, 1)), (1, qq(2, 2)), (-1, qq(3, 3))]),
               lin([(2, qq(2, 3)), (-2, qq(0, 1))])],
              [lin([(2, qq(1, 3)), (-2, qq(0, 2))]), lin([(2, qq(2, 3)), (2, qq(0, 1))]),
               lin([(1, qq(0, 0)), (-1, qq(1, 1)), (-1, qq(2, 2)), (1, qq(3, 3))])]]
        NQ = lin([(1, qq(i, i)) for i in range(4)])
        NQ2 = pmul(NQ, NQ)
        NNc = [[cv(x) for x in n] for n in NN]
        VHc = [[cv(x) for x in v] for v in VH]
        NHc = [cv(x) for x in NH]
        D0c, THc = cv(D0), cv(TH)

        def form(u, v):
            out = {}
            for a in range(3):
                for b in range(3):
                    if isz(u[a]) or isz(v[b]):
                        continue
                    out = padd(out, pscal(RQ[a][b], Rg_mul(u[a], v[b])))
            return out

        Rg_mul = (lambda x, y: mul(x, y)) if cv is IDENT else (lambda x, y: ivr(tuple(sorted((x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]))[::3])))
        Rn = []
        for a in range(3):
            out = {}
            for b in range(3):
                if not isz(NHc[b]):
                    out = padd(out, pscal(RQ[a][b], NHc[b]))
            Rn.append(out)

        def build(c):
            """W^4*Phi_k (W^4 > 0 is common to all candidates) = sum A_j c_j.R(Q)v_j + N^2 D0 - Theta N sum A, A = -M_J^{-1} R(Q) n-hat0."""
            A = []
            for jj in range(3):
                out = {}
                for a in range(3):
                    co = cv(neg(c['Minv'][jj][a]))
                    if not isz(co):
                        out = padd(out, pscal(Rn[a], co))
                A.append(out)
            Phi = {}
            sumA = {}
            for jj, j in enumerate(c['J']):
                X = form(NNc[j], VHc[c['alpha'][jj]])
                Phi = padd(Phi, pmul(A[jj], X))
                sumA = padd(sumA, A[jj])
            Pk = pmul(NQ, sumA)                 # N sum A (used for the control that shifts the target)
            Phi = padd(Phi, pscal(Pk, ng(THc)))
            Phi = padd(Phi, pscal(NQ2, D0c))
            return A, Phi, Pk
        return build

    # ------------------------------------------------------------------ 5. candidates and e_k
    say('== 4. (ii) candidates and the value e_k of order 0')
    slack = {}
    nNq, nS0, nm = L.num(Nq), L.num(S0), L.num(m_t)
    if MODE_IV:
        for g in range(nF):
            ctg = float(IVD['Ict'][g][0]) / nm
            for vi in range(nV):
                X_ = sum(float(imul(IVD['Icg'][g][a], IVD['IRv'][vi][a])[0]) for a in range(3))
                slack[(g, vi)] = nS0 - X_ / nNq - ctg                         # numerical (only used to choose the candidates)
    else:
        Rv = [mv(Rq, v) for v in VV]
        for g, cg in enumerate(NN):
            ctg = L.num(dot(cg, t_star)) / nm
            for vi in range(nV):
                slack[(g, vi)] = nS0 - L.num(dot(cg, Rv[vi])) / nNq - ctg      # numerical (only used to choose the candidates)
    fmin = {g: min(slack[(g, vi)] for vi in range(nV)) for g in range(nF)}
    DELTA = CFG.get('delta', 0.1)
    FACES = [g for g in range(nF) if fmin[g] < DELTA]
    VCH = {g: [vi for vi in range(nV) if slack[(g, vi)] < fmin[g] + DELTA] for g in FACES}
    say('rule (the enclosure rule of Sec. 5.6 of the paper): faces with margin < %.2f %s, on each face vertices within the minimum margin + %.2f %s'
        % (DELTA, FACES, DELTA, VCH))
    cands = []
    for J in itertools.combinations(FACES, 3):
        M5 = [[N5[j][r] for j in J] for r in range(3)]       # the columns are c_j
        dM = det3q(M5)
        if dM.iszero():
            continue
        Minv = [[c * dM.inv() for c in row] for row in adj3q(M5)]
        for alpha in itertools.product(*[VCH[j] for j in J]):
            cands.append(dict(J=J, alpha=alpha, Minv=[[q5(c) for c in row] for row in Minv]))
    say('number of candidates (M_J invertible):', len(cands))
    TH = S0

    tb = time.time()
    if not MODE_IV:
        build = polys(mk_ring('exact'), IDENT)
        for c in cands:
            c['A'], c['Phi'], c['Pk'] = build(c)
        say('expansion of Phi_k (exact): %.1f s' % (time.time() - tb))
    else:
        build_t = polys(mk_ring('trunc'), IDENT)
        build_i = polys(mk_ring('iv'), cv_iv)
        for c in cands:
            c['A'], c['Phi'], c['Pk'] = build_t(c)          # orders 0 and 1 exact (order 2 and above dropped)
            c['A_Iv'], c['Phi_Iv'], c['Pk_Iv'] = build_i(c)  # all orders as intervals
        say('expansion of Phi_k: orders 0 and 1 exact, the whole as rational intervals (the inputs W, U, normals, vertices, M_J^{-1} enclosed with relative width 2^-600, '
            'and rounded outward to the grid of 2^-700 at each product): %.1f s' % (time.time() - tb))
    CT = set(contacts)
    for c in cands:
        c['e_sign'] = sgn(c['Phi'].get(Z3, zero))
        c['A0_sign'] = [sgn(Aj.get(Z3, zero)) for Aj in c['A']]
        c['contact'] = all((c['J'][i], c['alpha'][i]) in CT for i in range(3))
    EK = dict(zero=sum(1 for c in cands if c['e_sign'] == 0), pos=sum(1 for c in cands if c['e_sign'] > 0),
              neg=sum(1 for c in cands if c['e_sign'] < 0), n=len(cands))
    say('e_k = 0 (exact): %d, e_k > 0: %d, e_k < 0: %d' % (EK['zero'], EK['pos'], EK['neg']))
    for k, c in enumerate(cands):
        if c['e_sign'] == 0 or c['contact'] or k < 40:
            say('  candidate %2d  J=%s alpha=%s  sign of e %+d  sign of A(p*) %s  contact only %s'
                % (k, list(c['J']), list(c['alpha']), c['e_sign'], c['A0_sign'], c['contact']))
    mism = [k for k, c in enumerate(cands) if c['contact'] != (c['e_sign'] == 0)]
    EK['mism'] = mism
    say('exception to "all 3 vertices are contacts" <=> "e_k = 0":', mism)
    say('  time %.1f s' % (time.time() - T0))

    loc = load(CFG['local'])
    key2k = {(tuple(c['J']), tuple(c['alpha'])): k for k, c in enumerate(cands)}
    their = [(tuple(c['J']), tuple(c['alpha'])) for c in loc['cands']]
    miss = [i for i, kk in enumerate(their) if kk not in key2k]
    say('original %d candidates (e_zero = %d). Those not in my own set: %s'
        % (len(their), sum(1 for c in loc['cands'] if c['e_zero']), miss))
    ez_ok = all(loc['cands'][i]['e_zero'] == (cands[key2k[their[i]]]['e_sign'] == 0)
                for i in range(len(their)) if their[i] in key2k)
    say('for the common candidates, e_zero and my own e_k = 0 agree:', ez_ok)
    EK['their'] = len(their)
    EK['ez_match'] = ez_ok
    assert not miss, 'needs a decision: an original candidate is not in the set of my own rule'
    tk = [key2k[kk] for kk in their]          # original index -> my own index

    # ------------------------------------------------------------------ 6. exact multipliers w*(j)
    say('== 5. (iii) weights w*(j) of the quadratic case: sum w*_k grad Phi_k(p*) = 0, sum w* = 1')
    Wsets = []
    for jdx, Wj in enumerate(loc['W']):
        S = [tk[i] for i in Wj['S']]
        if CFG.get('load_wset'):
            ws, dW = CFG['load_wset'](K, L, Wj['w'])     # w*_k = n_k / d (d is common to the set)
        else:
            ws, dW = [L.from_json(e) for e in Wj['w']], one
        if sgn(dW) < 0:                                   # w* = n/d: if d < 0 flip the signs of both (w* is the same)
            ws, dW = [neg(w_) for w_ in ws], neg(dW)
            say('  W%d: d < 0, so the signs of n and d were flipped' % jdx)
        s1 = zero
        for w_ in ws:
            s1 = add(s1, w_)
        sum_ok = sgn(sub(s1, dW)) == 0
        pos_ok = all(sgn(w_) > 0 for w_ in ws) and sgn(dW) > 0
        ez = all(cands[k]['e_sign'] == 0 for k in S)
        grad_ok = True
        for i in range(3):
            g_ = zero
            for w_, k in zip(ws, S):
                g_ = add(g_, mul(w_, cands[k]['Phi'].get(E3[i], zero)))
            grad_ok &= sgn(g_) == 0
        G = [[cands[k]['Phi'].get(E3[i], zero) for k in S] for i in range(3)]
        rank_ok = False
        if len(S) == 2:
            rank_ok = any(sgn(G[i][0]) != 0 for i in range(3))
        elif len(S) == 3:
            for r1, r2 in itertools.combinations(range(3), 2):
                for c1, c2 in itertools.combinations(range(3), 2):
                    m2 = sub(mul(G[r1][c1], G[r2][c2]), mul(G[r1][c2], G[r2][c1]))
                    if sgn(m2) != 0:
                        rank_ok = True
                        break
                if rank_ok:
                    break
        say('  W%d: candidates (my own indices) %s, sum w = 1: %s, w > 0: %s, e_k = 0: %s, sum w grad Phi = 0 (with my own Phi and my own coordinates): %s, solution unique: %s'
            % (jdx, S, sum_ok, pos_ok, ez, grad_ok, rank_ok))
        assert sum_ok and pos_ok and ez and grad_ok and rank_ok, 'needs a decision: check of w* failed'
        Wsets.append(dict(S=S, w=ws, d=dW, exact=(dW is one)))
    say('  (w* does not depend on the coordinates: the gradients of the candidates with e_k = 0 change, when R-hat is changed, only by a positive number and a matrix common to all candidates)')

    # ------------------------------------------------------------------ 7. intervals of the coefficients
    WID = Fr(1, 2 ** 200)

    def ival_poly(Pd, skip_const=True):
        return {m: L.ival(v, WID) for m, v in Pd.items() if not (skip_const and m == Z3)}

    tb = time.time()
    for k in set(tk):
        c = cands[k]
        if MODE_IV:
            c['Phi_I'] = {m: v for m, v in c['Phi_Iv'].items() if m != Z3}
            c['A_I'] = [{m: v for m, v in Aj.items() if m != Z3} for Aj in c['A_Iv']]
            c['A0'] = [Aj.get(Z3, zero) for Aj in c['A']]
            c['A0_lo'] = [L.ival(a0, WID)[0] for a0 in c['A0']]
            c['Pk_I'] = dict(c['Pk_Iv'])
            continue
        c['Phi_I'] = ival_poly(c['Phi'])
        c['A_I'] = [ival_poly(Aj) for Aj in c['A']]
        c['A0'] = [Aj.get(Z3, zero) for Aj in c['A']]
        c['A0_lo'] = [L.ival(a0, WID)[0] for a0 in c['A0']]
        c['Pk_I'] = ival_poly(c['Pk'], skip_const=False)
    def rel_ival(a, bits=240):
        """Interval of relative width about 2^-bits (for a nonzero element)."""
        I = L.ival(a, Fr(1, 2 ** 64))
        mag = max(abs(I[0]), abs(I[1]))
        if mag > 0:   # the width is a power of 2 (a large denominator of mag makes ival refine to excessive precision; P1x)
            e = mag.numerator.bit_length() - mag.denominator.bit_length() + 1   # 2^e > mag
            return L.ival(a, Fr(2) ** (e - bits))
        return L.ival(a, Fr(1, 2 ** bits))

    def imul(I, J):
        pr = [I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]]
        return (min(pr), max(pr))

    for Wj in Wsets:
        if Wj['exact'] and not MODE_IV:
            Psi = {}
            PsiP = {}
            for w_, k in zip(Wj['w'], Wj['S']):
                Psi = padd(Psi, pscal(cands[k]['Phi'], w_))
                PsiP = padd(PsiP, pscal(cands[k]['Pk'], w_))
            assert sgn(Psi.get(Z3, zero)) == 0 and all(sgn(Psi.get(e, zero)) == 0 for e in E3)
            Wj['Psi_I'] = {m: L.ival(v, WID) for m, v in Psi.items() if sum(m) >= 2}
            Wj['PsiP_I'] = ival_poly(PsiP, skip_const=False)
        else:
            # enclose the coefficients by the interval of w*_k = n_k/d (order 0 is e_k = 0 and order 1 is sum n_k grad Phi_k = 0, both shown exactly, so they are put to 0)
            Id = rel_ival(Wj['d'])
            assert Id[0] > 0
            wI = []
            for n_ in Wj['w']:
                In = rel_ival(n_)
                assert In[0] > 0
                wI.append((In[0] / Id[1], In[1] / Id[0]))
            Wj['wI'] = wI
            PsiI = {}
            PsiPI = {}
            for wi, k in zip(wI, Wj['S']):
                for m, I in cands[k]['Phi_I'].items():
                    if sum(m) >= 2:
                        J = imul(wi, I)
                        PsiI[m] = (PsiI[m][0] + J[0], PsiI[m][1] + J[1]) if m in PsiI else J
                for m, I in cands[k]['Pk_I'].items():
                    J = imul(wi, I)
                    PsiPI[m] = (PsiPI[m][0] + J[0], PsiPI[m][1] + J[1]) if m in PsiPI else J
            Wj['Psi_I'] = PsiI
            Wj['PsiP_I'] = PsiPI
            say('  W set %s: the weights are intervals of n_k/d (the inverse of d is not formed), largest width %.1e' % (Wj['S'], max(float(b - a) for a, b in wI)))
    say('intervals of the coefficients (width 2^-200): %.1f s. Orders 0 and 1 of Psi_j = sum w*_k Phi_k are exactly 0 as values (checked)' % (time.time() - tb))
    say('  (the test for 0 is by value: u = v = 0, or u, v have opposite signs and u^2 = D v^2. Because when D is a square in K, L is not a field)')

    # ------------------------------------------------------------------ 8. test of the boxes
    FACE_AX = {'x': 0, 'y': 1, 'z': 2}

    def lb_box(CI, ax, sg, free, rngs, rr_, deg_shift):
        """Lower bound by Lemma lb of sum_beta C_beta rho^{|beta|-deg_shift} theta^beta.
        theta_ax = sg, theta_free = m + r u, rho = m_rho + r_rho u3, u in [-1,1]^3. C_beta are rational intervals."""
        (a1, b1), (a2, b2) = rngs
        m1, h1 = (a1 + b1) / 2, (b1 - a1) / 2
        m2, h2 = (a2 + b2) / 2, (b2 - a2) / 2
        ra, rb = rr_
        mr, hr = (ra + rb) / 2, (rb - ra) / 2
        acc = {}

        def binom(m, h, n):
            return [(comb(n, i) * m ** (n - i) * h ** i, i) for i in range(n + 1)]

        for beta, (clo, chi) in CI.items():
            fac0 = Fr(sg) ** beta[ax]
            n_r = sum(beta) - deg_shift
            B1 = binom(m1, h1, beta[free[0]])
            B2 = binom(m2, h2, beta[free[1]])
            B3 = binom(mr, hr, n_r)
            for c1, i1 in B1:
                for c2, i2 in B2:
                    for c3, i3 in B3:
                        cc = fac0 * c1 * c2 * c3
                        if cc == 0:
                            continue
                        lo_, hi_ = (clo * cc, chi * cc) if cc > 0 else (chi * cc, clo * cc)
                        key = (i1, i2, i3)
                        if key in acc:
                            acc[key] = (acc[key][0] + lo_, acc[key][1] + hi_)
                        else:
                            acc[key] = (lo_, hi_)
        tot = Fr(0)
        for key, (lo_, hi_) in acc.items():
            if key == (0, 0, 0):
                tot += lo_
            elif all(e % 2 == 0 for e in key):
                tot += min(Fr(0), lo_)
            else:
                tot -= max(abs(lo_), abs(hi_))
        return tot

    def lin_min(CI, ax, sg, rngs, free):
        best_ = None
        for t1 in rngs[0]:
            for t2 in rngs[1]:
                th = [None] * 3
                th[ax] = Fr(sg)
                th[free[0]] = t1
                th[free[1]] = t2
                s = Fr(0)
                for i in range(3):
                    C = CI.get(E3[i])
                    if C is not None:
                        s += min(C[0] * th[i], C[1] * th[i])
                best_ = s if best_ is None or s < best_ else best_
        return best_

    def quad_ok(e_sign, e_lo, g, h, ra, rb):
        """e + g rho + h rho^2 >= 0 on [ra, rb]. e has an exact sign and (if positive) a lower end.
        If e = 0 it is rho(g + h rho), so g + h rho >= 0 at both ends (it is of degree 1, so both ends suffice)."""
        if e_sign < 0:
            return False
        if e_sign == 0:
            return g + h * ra >= 0 and g + h * rb >= 0
        f = lambda r: e_lo + g * r + h * r * r
        if f(ra) < 0 or f(rb) < 0:
            return False
        if h > 0:
            v = -g / (2 * h)
            if ra < v < rb and e_lo - g * g / (4 * h) < 0:
                return False
        return True

    def A_ok(k, ax, sg, free, rngs, ra, rb):
        """A^{(k)} >= 0 on the box: A_j = a0 + rho a1(theta) + rho^2 a2(theta). If a0 = 0 (exact), in the form divided by rho."""
        c = cands[k]
        for j in range(3):
            s0_ = c['A0_sign'][j]
            if s0_ < 0:
                return False
            CI = c['A_I'][j]
            g1 = lin_min({m: v for m, v in CI.items() if sum(m) == 1}, ax, sg, rngs, free)
            h2 = lb_box({m: v for m, v in CI.items() if sum(m) >= 2}, ax, sg, free, rngs, (ra, rb), 2)
            if not quad_ok(s0_, c['A0_lo'][j], g1, h2, ra, rb):
                return False
        return True

    def accept(lam, dlt, ax, sg, free, rngs, ra, rb, dth=None):
        """lam: {index of W: rational}, dlt: {my own candidate: rational}. dth: shift of the target (for the control; if None, Theta = S0)."""
        used = set(k for k, w_ in dlt.items() if w_ > 0)
        for j, l_ in lam.items():
            if l_ > 0:
                used |= set(Wsets[j]['S'])
        if not used:
            return False, 'weights are empty'
        for k in used:
            if not A_ok(k, ax, sg, free, rngs, ra, rb):
                return False, 'A'
        CI = {}

        def acc(m, I, w_):
            lo_, hi_ = (I[0] * w_, I[1] * w_) if w_ >= 0 else (I[1] * w_, I[0] * w_)
            CI[m] = (CI[m][0] + lo_, CI[m][1] + hi_) if m in CI else (lo_, hi_)

        e_exact = zero
        e_lo_c, e_hi_c = Fr(0), Fr(0)
        for j, l_ in lam.items():
            for m, I in Wsets[j]['Psi_I'].items():
                acc(m, I, l_)
            if dth is not None:
                for m, I in Wsets[j]['PsiP_I'].items():
                    if m == Z3:
                        lo_, hi_ = sorted((-I[0] * dth * l_, -I[1] * dth * l_))
                        e_lo_c += lo_
                        e_hi_c += hi_
                    else:
                        acc(m, I, -dth * l_)
        for k, d_ in dlt.items():
            for m, I in cands[k]['Phi_I'].items():
                acc(m, I, d_)
            if cands[k]['e_sign'] != 0:
                e_exact = add(e_exact, scal(cands[k]['Phi'].get(Z3, zero), d_))
            if dth is not None:
                for m, I in cands[k]['Pk_I'].items():
                    if m == Z3:
                        lo_, hi_ = sorted((-I[0] * dth * d_, -I[1] * dth * d_))
                        e_lo_c += lo_
                        e_hi_c += hi_
                    else:
                        acc(m, I, -dth * d_)
        if dth is None:
            e_sign = 0 if L.is_zero(e_exact) else sgn(e_exact)
            e_lo = L.ival(e_exact, WID)[0] if e_sign > 0 else Fr(0)
        else:
            if not L.is_zero(e_exact):
                Ie = L.ival(e_exact, WID)
                e_lo_c += Ie[0]
                e_hi_c += Ie[1]
            if e_hi_c < 0:
                return False, 'e<0'
            if e_lo_c <= 0:
                return False, 'the sign of e is not fixed by the interval'
            e_sign, e_lo = 1, e_lo_c
        lin_part = {m: v for m, v in CI.items() if sum(m) == 1}
        g1 = lin_min(lin_part, ax, sg, rngs, free) if lin_part else Fr(0)
        h2 = lb_box({m: v for m, v in CI.items() if sum(m) >= 2}, ax, sg, free, rngs, (ra, rb), 2)
        return quad_ok(e_sign, e_lo, g1, h2, ra, rb), (g1, h2)

    boxes = []
    for face, lst in loc['cert'].items():
        for b in lst:
            boxes.append((face, b))
    RHO0 = Fr(CFG['rho0'])
    RHO1 = RHO0 + Fr(1, 2 ** 60)
    say('== 6. (iii) boxes of the neighbourhood (Lemma Q, c = p*, Theta = S0, conclusion >=): %d boxes, rho0 = %s, rho1 = rho0 + 2^-60' % (len(boxes), RHO0))
    assert Fr(loc['rho0']) == RHO0 and Fr(loc['rho1']) == RHO1

    cover_ok = sorted(loc['cert']) == sorted(['x=+1', 'x=-1', 'y=+1', 'y=-1', 'z=+1', 'z=-1'])
    for face, lst in loc['cert'].items():
        bx = [[(Fr(a), Fr(b_)) for a, b_ in b['box']] for b in lst]
        vol = sum((r[1] - r[0]) * (t1[1] - t1[0]) * (t2[1] - t2[0]) for r, t1, t2 in bx)
        cover_ok &= vol == RHO1 * 4
        cover_ok &= all(r[0] >= 0 and r[1] <= RHO1 and -1 <= t1[0] and t1[1] <= 1 and -1 <= t2[0] and t2[1] <= 1
                        for r, t1, t2 in bx)
        for i in range(len(bx)):
            for j in range(i + 1, len(bx)):
                if all(max(bx[i][a][0], bx[j][a][0]) < min(bx[i][a][1], bx[j][a][1]) for a in range(3)):
                    cover_ok = False
    say('cover: on each of the 6 faces the sum of the volumes of the boxes = rho1*4, interiors do not meet, inside [0, rho1]x[-1,1]^2 ->', cover_ok)
    say('  -> covers the cube ||p - p*||_inf <= rho1 (the boxes are closed and a finite union is closed. The rest is an open set of measure 0, hence empty)')

    n_ok = 0
    n_pure = 0
    fails = []
    t_box = time.time()
    for bi, (face, b) in enumerate(boxes):
        ax = FACE_AX[face[0]]
        sg = 1 if face[2] == '+' else -1
        free = [i for i in range(3) if i != ax]
        (ra, rb), r1, r2 = [(Fr(a), Fr(b_)) for a, b_ in b['box']]
        rngs = [r1, r2]
        dlt = {tk[int(kk)]: Fr(w_) for kk, w_ in b['w'].items()}
        lam = {int(jj): Fr(l_) for jj, l_ in b['lam'].items()}
        ok, info = accept(lam, dlt, ax, sg, free, rngs, ra, rb)
        if not dlt:
            n_pure += 1
        n_ok += ok
        if not ok:
            fails.append((bi, face, b['box'], info))
        if bi < 4 or not ok:
            say('  box %4d %s rho in [%.3g,%.3g] theta in %s x %s lambda=%s delta=%s: %s %s'
                % (bi, face, float(ra), float(rb), [float(v) for v in r1], [float(v) for v in r2],
                   {k: float(v) for k, v in lam.items()}, {k: float(v) for k, v in dlt.items()},
                   'accepted' if ok else 'not accepted',
                   info if not ok else ('g=%.3e h=%.3e' % (float(info[0]), float(info[1])))))
        if bi % 100 == 99:
            say('  ... %d boxes, %.1f s' % (bi + 1, time.time() - t_box))
    say('(iii) result: accepted %d / %d boxes (%d boxes with lambda only), %.1f s' % (n_ok, len(boxes), n_pure, time.time() - t_box))
    LOC = dict(n_ok=n_ok, n=len(boxes), pure=n_pure, cover=cover_ok, fails=fails[:20])

    # ------------------------------------------------------------------ 9. control (shift the target by +-2^-100)
    say('== 7. control: shift the target to S0 +- 2^-100 (on the boxes whose lower end of rho is 0)')
    CTRL = {}
    for lab_, dth in (('S0 + 2^-100', Fr(1, 2 ** 100)), ('S0 - 2^-100', Fr(-1, 2 ** 100))):
        nacc = ntot = 0
        for face, b in boxes:
            (ra, rb), r1, r2 = [(Fr(a), Fr(b_)) for a, b_ in b['box']]
            if ra != 0:
                continue
            ax = FACE_AX[face[0]]
            sg = 1 if face[2] == '+' else -1
            free = [i for i in range(3) if i != ax]
            dlt = {tk[int(kk)]: Fr(w_) for kk, w_ in b['w'].items()}
            lam = {int(jj): Fr(l_) for jj, l_ in b['lam'].items()}
            ok, _ = accept(lam, dlt, ax, sg, free, [r1, r2], ra, rb, dth=dth)
            nacc += ok
            ntot += 1
        say('  target %s: accepted %d / %d' % (lab_, nacc, ntot))
        CTRL[lab_] = (nacc, ntot)

    # ------------------------------------------------------------------ 10. consistency of the constants
    say('== 8. (iv) consistency of the constants')
    far = load(CFG['far'])
    Sbar = Fr(far['params']['Sbar'])
    rho_ok = Fr(far['params']['RHO0']) == RHO0 == Fr(loc['rho0'])
    say('rho0: far RHO0 =', far['params']['RHO0'], ', neighbourhood rho0 =', loc['rho0'], ', paper (table tab:equality) =', CFG['rho0'],
        '→', rho_ok)
    dS = sub(L.const(Sbar), S0)
    say('sign of Sbar - C0 s0:', sgn(dS), ' value ~ %.4e (paper Sec. 5.7: 1.77e-18 to 1.0e-17)' % L.num(dS, 200))
    Tf = Fr(far['params']['T'])
    T_ok = sgn(sub(L.const(Tf), sub(L.const(Sbar), D0))) >= 0
    say('T =', Tf, '(table of Appendix A: %s)' % CFG['paper_T'], Tf == Fr(CFG['paper_T']),
        '. Sec. 3.3: Sbar - r_in|c_g| <= T (the piece and the container are the same solid and |n_f| = |c_g|, so r_in|c_g| = D0 = C0):', T_ok)
    say('far numbers: evaluated %d, accepted %d, discarded %d, to local %d (table tab:equality: %s)'
        % (far['evaluated'], far['A'], far['D'], far['L'], CFG['paper_far']))
    DEN = 2 ** far['params']['DEN_exp']
    kinds = {}
    L_ok = True
    nL = 0
    with gzip.open(DIR + CFG['far_boxes'], 'rt', encoding='utf8') as g:
        for line in g:
            r = json.loads(line)
            kinds[r['k']] = kinds.get(r['k'], 0) + 1
            if r['k'] == 'L':
                nL += 1
                L_ok &= r['c'] == 0 and all(abs(Fr(v, DEN)) <= RHO0 for v in r['lo'] + r['hi'])
    say('kinds of far leaves:', kinds, ' all %d L leaves have ||p||_inf <= rho0 in chart 0: %s' % (nL, L_ok))
    sbar_r = Fr(far['d44']['sbar'])
    say('far d44.sbar =', far['d44']['sbar'], ': sign of sbar - s0', sgn(sub(L.const(sbar_r), x)),
        ', Sbar >= C0*sbar:', sgn(sub(L.const(Sbar), mul(C0, L.const(sbar_r)))) >= 0)
    sb = Fr(CFG['paper_sbar'])
    sup = Fr(CFG['paper_sup'])
    enc_ok = sgn(sub(x, L.const(sb))) >= 0 and sgn(sub(L.const(sup), x)) > 0
    say('enclosure: sbar = %s <= s0, s0 < s_up with 20 digits (%s): %s' % (CFG['paper_sbar'], CFG['paper_sup'], enc_ok))
    say('P(s0) = 0: the generator is s0 itself (K = Q[x]/(P)). By Sturm there is one root in the interval, and %d roots above it' % n_above)
    CONST = dict(rho=rho_ok, dS=L.num(dS, 200), dS_sign=sgn(dS), T=(Tf == Fr(CFG['paper_T']) and T_ok),
                 far=(far['evaluated'], far['A'], far['D'], far['L']), kinds=kinds,
                 Lleaves=L_ok, enc=enc_ok, dec=dec_ok, roots=(n_real, n_above))
    try:
        import psutil
        say('peak working memory: %.0f MB' % (psutil.Process().memory_info().peak_wset / 2 ** 20))
    except Exception as ex:  # noqa: BLE001
        say('no memory measurement:', ex)
    say('total time %.1f s' % (time.time() - T0))
    return dict(UP=UP, EK=EK, LOC=LOC, CTRL=CTRL, CONST=CONST)
