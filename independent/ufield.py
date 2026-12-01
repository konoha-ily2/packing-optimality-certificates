"""P1k step 2: the ring "not reduced by f" for icoinico. A value is (P0 + sqrt5 P1 + sqrt(D) (P2 + sqrt5 P3)) / den (P_i are polynomials in x with integer coefficients).

The remainder modulo f (an element of K = Q[x]/(f)) has very large coefficients (degree 48, leading coefficient of 23 digits), so
multiplication is done on the polynomials in x as they are (reduced to a single integer multiplication by Kronecker substitution).
- sign: each part is enclosed on a rational interval of x = s0 by Horner with integers only (sqrt5 and sqrt(D) are also rational intervals). Only when the interval keeps containing 0,
- test for 0: each part is mapped to an element of K (lfield.KX.from_x), sqrt5 to the element r5 of K and D to an element of K, and decided exactly by the sign in lfield.LX.
It has the same operation names as lfield.LX (add, mul, sign, ival, ...), so it can be used from symeq.py as it is.
"""
from fractions import Fraction as Fr
from math import gcd

from lfield import LX, sqrt_ival


def _trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def _pack(a, B):
    nb = (B + 7) // 8
    return int.from_bytes(b''.join(c.to_bytes(nb, 'little') for c in a), 'little'), nb


def _unpack(N, nb, n):
    bs = N.to_bytes(nb * n + 8, 'little')
    return [int.from_bytes(bs[i * nb:(i + 1) * nb], 'little') for i in range(n)]


def _mul_nonneg(a, b):
    """Product of polynomials with non-negative integer coefficients (Kronecker)."""
    if not a or not b:
        return []
    ma = max(a)
    mb = max(b)
    if ma == 0 or mb == 0:
        return []
    B = ma.bit_length() + mb.bit_length() + min(len(a), len(b)).bit_length() + 1
    A, nb = _pack(a, B)
    Bv, _ = _pack(b, nb * 8)
    n = len(a) + len(b) - 1
    return _unpack(A * Bv, nb, n)


def pmulz(a, b):
    """Product of polynomials with integer coefficients (lowest degree first). Split into positive and negative parts: 4 non-negative products."""
    if not a or not b:
        return []
    if len(a) * len(b) <= 64:
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] += x * y
        return _trim(r)
    ap = [c if c > 0 else 0 for c in a]
    an = [-c if c < 0 else 0 for c in a]
    bp = [c if c > 0 else 0 for c in b]
    bn = [-c if c < 0 else 0 for c in b]
    n = len(a) + len(b) - 1
    out = [0] * n
    for s, x, y in ((1, ap, bp), (-1, ap, bn), (-1, an, bp), (1, an, bn)):
        pr = _mul_nonneg(x, y)
        for i, c in enumerate(pr):
            if c:
                out[i] += s * c
    return _trim(out)


def padd_(a, b, ca=1, cb=1):
    n = max(len(a), len(b))
    r = [(a[i] * ca if i < len(a) else 0) + (b[i] * cb if i < len(b) else 0) for i in range(n)]
    return _trim(r)


def pscal_(a, c):
    return [x * c for x in a] if c else []


class UL:
    """An element is (P0, P1, P2, P3, den). Value = (P0 + sqrt5 P1 + y (P2 + sqrt5 P3)) / den, y = sqrt(D), D = (Da + sqrt5 Db)/Dd."""

    def __init__(self, K, Lred, r5K, Dparts):
        self.K = K              # lfield.KX (generator x = s0; the interval comes from here)
        self.Lred = Lred        # lfield.LX (used for the test for 0)
        self.r5K = r5K          # sqrt5 inside K
        Da, Db, Dd = Dparts     # D = (Da + sqrt5 Db) / Dd (integer polynomials in x)
        self.Da, self.Db, self.Dd = Da, Db, Dd
        self.zero = ([], [], [], [], 1)
        self.one = ([1], [], [], [], 1)
        self._xcache = {}
        self.n_exact = 0

    # ------------------------------------------------ construction
    def const(self, q):
        q = Fr(q)
        return self.norm(([q.numerator] if q.numerator else [], [], [], [], q.denominator))

    def y(self):
        return ([], [], [1], [], 1)

    def r5(self):
        return ([], [1], [], [], 1)

    def xel(self):
        return ([0, 1], [], [], [], 1)

    def from_parts(self, parts):
        """parts: four {num_low_to_high, den} (u, ur5, v, vr5)."""
        dens = [int(p['den']) for p in parts]
        L_ = 1
        for d in dens:
            L_ = L_ * d // gcd(L_, d)
        Ps = []
        for p, d in zip(parts, dens):
            Ps.append(_trim([int(c) * (L_ // d) for c in p['num_low_to_high']]))
        return self.norm((Ps[0], Ps[1], Ps[2], Ps[3], L_))

    def norm(self, a):
        P0, P1, P2, P3, den = a
        if den < 0:
            P0, P1, P2, P3, den = [-c for c in P0], [-c for c in P1], [-c for c in P2], [-c for c in P3], -den
        g = den
        for P in (P0, P1, P2, P3):
            for c in P:
                g = gcd(g, c)
                if g == 1:
                    return (P0, P1, P2, P3, den)
        if g > 1:
            return ([c // g for c in P0], [c // g for c in P1], [c // g for c in P2], [c // g for c in P3], den // g)
        return a

    # ------------------------------------------------ arithmetic
    def add(self, a, b):
        da, db = a[4], b[4]
        g = gcd(da, db)
        ma, mb = db // g, da // g
        return self.norm(tuple(padd_(a[i], b[i], ma, mb) for i in range(4)) + (da * ma,))

    def neg(self, a):
        return ([-c for c in a[0]], [-c for c in a[1]], [-c for c in a[2]], [-c for c in a[3]], a[4])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def scal(self, a, q):
        q = Fr(q)
        if q == 0:
            return self.zero
        return self.norm(tuple(pscal_(a[i], q.numerator) for i in range(4)) + (a[4] * q.denominator,))

    def is_zero(self, a):
        return not (a[0] or a[1] or a[2] or a[3])

    def _m5(self, p, q, p2, q2):
        """(p + sqrt5 q)(p2 + sqrt5 q2) = (pp2 + 5 qq2) + sqrt5 (pq2 + qp2)."""
        return (padd_(pmulz(p, p2), pmulz(q, q2), 1, 5), padd_(pmulz(p, q2), pmulz(q, p2)))

    def mul(self, a, b):
        A0, A1, A2, A3, da = a
        B0, B1, B2, B3, db = b
        yA = bool(A2 or A3)
        yB = bool(B2 or B3)
        u0, u1 = self._m5(A0, A1, B0, B1)
        if not yA and not yB:
            return self.norm((u0, u1, [], [], da * db))
        v0, v1 = [], []
        if yB:
            t0, t1 = self._m5(A0, A1, B2, B3)
            v0, v1 = padd_(v0, t0), padd_(v1, t1)
        if yA:
            t0, t1 = self._m5(A2, A3, B0, B1)
            v0, v1 = padd_(v0, t0), padd_(v1, t1)
        if yA and yB:
            w0, w1 = self._m5(A2, A3, B2, B3)         # × D = (Da + √5 Db)/Dd
            z0, z1 = self._m5(w0, w1, self.Da, self.Db)
            Dd = self.Dd
            return self.norm((padd_(pscal_(u0, Dd), z0), padd_(pscal_(u1, Dd), z1),
                              pscal_(v0, Dd), pscal_(v1, Dd), da * db * Dd))
        return self.norm((u0, u1, v0, v1, da * db))

    # ------------------------------------------------ intervals
    def _xint(self, lev):
        if lev not in self._xcache:
            self.K.F._need(lev)
            lo, hi = self.K.F.levels[lev]
            l_ = self.K.l
            self._xcache[lev] = (lo / l_, hi / l_)
        return self._xcache[lev]

    @staticmethod
    def _horner(P, lo, hi, prec=None):
        """Enclose the integer-coefficient polynomial P for x in [lo, hi] (0 < lo). With integers in fixed point 2^-prec, rounding outward at each step."""
        if not P:
            return (Fr(0), Fr(0))
        if prec is None:
            prec = max(lo.denominator.bit_length(), hi.denominator.bit_length()) + 64
        S = 1 << prec
        Xl = (lo.numerator * S) // lo.denominator                 # round down
        Xh = -((-hi.numerator * S) // hi.denominator)             # round up
        A = B = 0                                                 # value x 2^prec
        for c in reversed(P):
            pr = (A * Xl, A * Xh, B * Xl, B * Xh)
            A = (min(pr) >> prec) + (c << prec if c >= 0 else -((-c) << prec))
            B = -((-max(pr)) >> prec) + (c << prec if c >= 0 else -((-c) << prec))
        return Fr(A, S), Fr(B, S)

    @staticmethod
    def _imul(I, J):
        pr = (I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])
        return (min(pr), max(pr))

    def _ival_lev(self, a, lev):
        lo, hi = self._xint(lev)
        bits = lev + 16
        r5I = sqrt_ival((Fr(5), Fr(5)), bits=bits)
        I0 = self._horner(a[0], lo, hi)
        I1 = self._imul(self._horner(a[1], lo, hi), r5I)
        val = (I0[0] + I1[0], I0[1] + I1[1])
        if a[2] or a[3]:
            Da = self._horner(self.Da, lo, hi)
            Db = self._imul(self._horner(self.Db, lo, hi), r5I)
            DI = ((Da[0] + Db[0]) / self.Dd, (Da[1] + Db[1]) / self.Dd)
            yI = sqrt_ival(DI, bits=bits)
            I2 = self._horner(a[2], lo, hi)
            I3 = self._imul(self._horner(a[3], lo, hi), r5I)
            vI = self._imul((I2[0] + I3[0], I2[1] + I3[1]), yI)
            val = (val[0] + vI[0], val[1] + vI[1])
        return (val[0] / a[4], val[1] / a[4])

    def ival(self, a, width=Fr(1, 2 ** 200)):
        if self.is_zero(a):
            return (Fr(0), Fr(0))
        lev = 128
        while True:
            I = self._ival_lev(a, lev)
            if I[1] - I[0] <= width:
                return I
            lev *= 2
            if lev > 60000:
                raise RuntimeError('the interval does not get narrower')

    def num(self, a, bits=80):
        return float(self.ival(a, Fr(1, 2 ** bits))[0])

    # ------------------------------------------------ sign and zero
    def to_red(self, a):
        """Map to a pair of elements of K (elements of lfield.LX) (the remainder modulo f)."""
        K = self.K
        r5 = self.r5K
        u = K.add(K.from_x(a[0]), K.mul(r5, K.from_x(a[1])))
        v = K.add(K.from_x(a[2]), K.mul(r5, K.from_x(a[3])))
        return (K.scal(u, Fr(1, a[4])), K.scal(v, Fr(1, a[4])))

    def sign(self, a):
        if self.is_zero(a):
            return 0
        lev = 256
        while lev <= 8192:
            I = self._ival_lev(a, lev)
            if I[0] > 0:
                return 1
            if I[1] < 0:
                return -1
            lev *= 2
        self.n_exact += 1
        return self.Lred.sign(self.to_red(a))
