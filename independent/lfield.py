"""P1k step 2: the field K = Q[x]/(f) (f need not be monic) and its quadratic extension L = K[y]/(y^2 - D).

An independent re-implementation (the existing checking code was not read). It builds on kfield.py of step 1a (written by us).
Only Python int and fractions.Fraction are used.

- K: putting z = l*x with l the leading coefficient of f, g(z) = l^(d-1) f(z/l) is monic with integer coefficients.
  Internally kfield.Field(g) is used, and an element written as a polynomial in x (the JSON format) is read after converting to a polynomial in z.
- L: an element is (u, v) (u, v are elements of K) with value u + v*sqrt(D) (sqrt(D) > 0). The test for 0 is u = v = 0,
  or u and v have opposite signs and u^2 = D v^2 (only then is the value 0).
"""
from fractions import Fraction as Fr
from math import isqrt

from kfield import Field, sturm_seq, sign_changes, sign_changes_inf, peval_fr


def monic_of(f):
    """f (integers, lowest degree first) -> (g, l). g(z) = l^(d-1) f(z/l)."""
    f = [int(c) for c in f]
    d = len(f) - 1
    l = f[-1]
    assert l > 0
    g = [f[i] * l ** (d - 1 - i) for i in range(d)] + [1]
    return g, l


def root_count(f, lo, hi):
    """By a Sturm sequence: the total number of real roots, the number of roots in (lo, hi], the number of roots above hi."""
    seq = sturm_seq(f)
    n_real = sign_changes_inf(seq, plus=False) - sign_changes_inf(seq, plus=True)
    n_in = sign_changes(seq, lo) - sign_changes(seq, hi)
    n_above = sign_changes(seq, hi) - sign_changes_inf(seq, plus=True)
    return n_real, n_in, n_above


class KX:
    """Hold K = Q[x]/(f) as the monic field in z = l*x. x = s0 is the one and only root of f in the interval [lo, hi]."""

    def __init__(self, f, lo, hi):
        self.f = [int(c) for c in f]
        self.d = len(self.f) - 1
        self.g, self.l = monic_of(self.f)
        lo, hi = Fr(lo), Fr(hi)
        assert peval_fr(self.f, lo) != 0 and peval_fr(self.f, hi) != 0
        assert (peval_fr(self.f, lo) > 0) != (peval_fr(self.f, hi) > 0)
        self.F = Field(self.g, lo * self.l, hi * self.l)
        F = self.F
        self.add, self.sub, self.mul, self.neg, self.scal = F.add, F.sub, F.mul, F.neg, F.scal
        self.is_zero, self.sign = F.is_zero, F.sign
        self.zero = F.const(0)
        self.one = F.const(1)

    def const(self, q):
        return self.F.const(q)

    def x(self):
        """The generator x = s0 = z / l."""
        return self.F.scal(self.F.gen(), Fr(1, self.l))

    def from_x(self, nums, den=1):
        """Turn sum nums[i] x^i / den (the degree may be d or more) into an element of K."""
        nums = [int(c) for c in nums]
        while nums and nums[-1] == 0:
            nums.pop()
        if not nums:
            return self.zero
        M = len(nums) - 1
        l = self.l
        zn = [nums[i] * l ** (M - i) for i in range(M + 1)]       # Σ zn_i z^i / (den·l^M)
        d = self.d
        g = self.g
        while len(zn) > d:                                        # reduce z^k (k >= d) to the remainder modulo g
            top = zn.pop()
            k = len(zn)
            if top:
                for i in range(d):
                    zn[k - d + i] -= top * g[i]
        return self.F.el(zn + [0] * (d - len(zn)), int(den) * l ** M)

    def from_json(self, e):
        return self.from_x(e['num_low_to_high'], e['den'])

    def ival(self, a, width=Fr(1, 2 ** 200)):
        return self.F.interval(a, width)

    def num(self, a, bits=80):
        return float(self.F.interval(a, Fr(1, 2 ** bits))[0])


def sqrt_ival(I, bits=260):
    """Rational interval (outward) enclosing the square root from a positive rational interval [a, b]."""
    a, b = I
    assert a > 0
    S = 2 ** bits
    lo = Fr(isqrt(int(a * S * S)), S)
    while lo * lo > a:
        lo -= Fr(1, S)
    hi = Fr(isqrt(int(b * S * S) + 1) + 1, S)
    assert hi * hi >= b
    return lo, hi


class LX:
    """L = K[y]/(y^2 - D), y -> +sqrt(D). D is an element of K with D > 0."""

    def __init__(self, K, D):
        self.K = K
        self.D = D
        assert K.sign(D) > 0
        self.zero = (K.zero, K.zero)
        self.one = (K.one, K.zero)
        self._sq = {}

    def const(self, q):
        return (self.K.const(q), self.K.zero)

    def k(self, u):
        return (u, self.K.zero)

    def y(self):
        return (self.K.zero, self.K.one)

    def from_json(self, e):
        K = self.K
        return (K.from_json(e['u']), K.from_json(e['v']) if e['v']['num_low_to_high'] else K.zero)

    def add(self, a, b):
        K = self.K
        return (K.add(a[0], b[0]), K.add(a[1], b[1]))

    def sub(self, a, b):
        K = self.K
        return (K.sub(a[0], b[0]), K.sub(a[1], b[1]))

    def neg(self, a):
        return (self.K.neg(a[0]), self.K.neg(a[1]))

    def scal(self, a, q):
        return (self.K.scal(a[0], q), self.K.scal(a[1], q))

    def mul(self, a, b):
        K = self.K
        u1, v1 = a
        u2, v2 = b
        zv1 = K.is_zero(v1)
        zv2 = K.is_zero(v2)
        if zv1 and zv2:
            return (K.mul(u1, u2), K.zero)
        if zv1:
            return (K.mul(u1, u2), K.mul(u1, v2))
        if zv2:
            return (K.mul(u1, u2), K.mul(v1, u2))
        uu = K.mul(u1, u2)
        vv = K.mul(v1, v2)
        cross = K.sub(K.sub(K.mul(K.add(u1, v1), K.add(u2, v2)), uu), vv)
        return (K.add(uu, K.mul(self.D, vv)), cross)

    def is_zero(self, a):
        return self.K.is_zero(a[0]) and self.K.is_zero(a[1])

    def _sqrtD(self, bits):
        if bits not in self._sq:
            I = self.K.ival(self.D, Fr(1, 2 ** (2 * bits + 8)))
            self._sq[bits] = sqrt_ival(I, bits=2 * bits + 8)
        return self._sq[bits]

    def ival(self, a, width=Fr(1, 2 ** 200)):
        """Rational interval enclosing the value u + v sqrt(D)."""
        K = self.K
        u, v = a
        Iu = K.ival(u, width / 4)
        if K.is_zero(v):
            return Iu
        bits = width.denominator.bit_length() + 8
        Iv = K.ival(v, Fr(1, 2 ** (bits + 80)))
        mag = int(abs(Iv[0]) + abs(Iv[1])) + 1
        s = self._sqrtD(bits + mag.bit_length() + 4)
        prods = [Iv[0] * s[0], Iv[0] * s[1], Iv[1] * s[0], Iv[1] * s[1]]
        return (Iu[0] + min(prods), Iu[1] + max(prods))

    def sign(self, a):
        """Sign (exact). When the signs of u, v are opposite, decide by the sign of u^2 - D v^2."""
        K = self.K
        u, v = a
        if K.is_zero(v):
            return K.sign(u)
        if K.is_zero(u):
            return K.sign(v)
        su, sv = K.sign(u), K.sign(v)
        if su == sv:
            return su
        nrm = K.sub(K.mul(u, u), K.mul(self.D, K.mul(v, v)))
        return su * K.sign(nrm)

    def num(self, a, bits=80):
        return float(self.ival(a, Fr(1, 2 ** bits))[0])


# ---------------------------------------------------------------- inverse (extended Euclid, Q coefficients)
def _pdivmod(a, b):
    """Division of polynomials with Q coefficients (lowest degree first)."""
    a = [Fr(c) for c in a]
    b = [Fr(c) for c in b]
    while b and b[-1] == 0:
        b.pop()
    q = [Fr(0)] * max(len(a) - len(b) + 1, 1)
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        sh = len(a) - len(b)
        q[sh] = c
        for i in range(len(b)):
            a[sh + i] -= c * b[i]
        a.pop()
        while a and a[-1] == 0:
            a.pop()
    return q, a


def _pmul(a, b):
    if not a or not b:
        return []
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return r


def _psub(a, b):
    n = max(len(a), len(b))
    r = [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    while r and r[-1] == 0:
        r.pop()
    return r


def _monic(p):
    lc = p[-1]
    return [c / lc for c in p], lc


def kx_inv(K, a):
    """Inverse of an element a != 0 of K (returned after checking a*b = 1 exactly)."""
    F = K.F
    nums, den = a
    r0, r1 = [Fr(c) for c in F.f], [Fr(c) for c in nums]
    while r1 and r1[-1] == 0:
        r1.pop()
    assert r1, 'inverse of 0'
    s0, s1 = [], [Fr(1)]           # r_i ≡ s_i·a (mod g)
    r1, lc = _monic(r1)
    s1 = [c / lc for c in s1]
    while len(r1) > 1:
        q, r = _pdivmod(r0, r1)
        s = _psub(s0, _pmul(q, s1))
        r0, s0 = r1, s1
        if not r:
            raise RuntimeError('a and g have a common factor')
        r, lc = _monic(r)
        r1, s1 = r, [c / lc for c in s]
    # r1 = [1] (the constant 1, monic), so s1*nums == 1, a = nums/den -> a^{-1} = den*s1
    s1 = [c * den for c in s1]
    L_ = 1
    for c in s1:
        L_ = L_ * c.denominator // __import__('math').gcd(L_, c.denominator)
    b = F.el([int(c * L_) for c in s1] + [0] * (F.d - len(s1)), L_)
    assert F.is_zero(F.sub(F.mul(a, b), F.const(1))), 'check of the inverse failed'
    return b


def lx_inv(L, a):
    """Inverse of an element of L: (u + y v)^{-1} = (u - y v)/(u^2 - D v^2). It is checked that the norm is not 0."""
    K = L.K
    u, v = a
    nrm = K.sub(K.mul(u, u), K.mul(L.D, K.mul(v, v)))
    if not K.is_zero(nrm):
        ni = kx_inv(K, nrm)
        b = (K.mul(u, ni), K.neg(K.mul(v, ni)))
        assert L.is_zero(L.sub(L.mul(a, b), L.one))
        return b
    # The norm is 0: D = (u/v)^2 is a square in K. Make sqrt(D) of the value an element delta of K, and form the inverse of the value u + delta v in K
    assert L.sign(a) != 0, 'inverse of an element whose value is 0'
    dl = K.neg(K.mul(u, kx_inv(K, v)))
    if K.sign(dl) < 0:
        dl = K.neg(dl)
    assert K.is_zero(K.sub(K.mul(dl, dl), L.D))
    val = K.add(u, K.mul(dl, v))
    b = (kx_inv(K, val), K.zero)
    assert L.sign(L.sub(L.mul(a, b), L.one)) == 0
    return b


# ---------------------------------------------------------------- making the interval of the generator finer quickly (Newton, integers only)
def _g_sign_at(g, N, P):
    """Exact sign of g(N/2^P). Horner with integers scaled by 2^P."""
    d = len(g) - 1
    acc = g[d]
    for i in range(d - 1, -1, -1):
        acc = acc * N + (g[i] << (P * (d - i)))
    return (acc > 0) - (acc < 0)


def fast_levels(K, B=1 << 16):
    """Make the interval of the generator z of KX finer, by making with Newton an approximation R of about 2^-B.
    After checking exactly that g changes sign on [R - eps, R + eps] (eps = 2^-(B-2)),
    at each depth k put the cell of the grid of width 2^-k of the initial interval that contains R (in place of kfield.Field.refine)."""
    F = K.F
    g = F.f
    lo0, hi0 = F.levels[0]
    W0 = hi0 - lo0
    # initial approximation (64 bisections)
    for _ in range(64):
        F.refine()
    lo, hi = F.levels[-1]
    P = 64
    X = int(((lo + hi) / 2) * (1 << P))
    d = len(g) - 1
    gp = [i * g[i] for i in range(1, d + 1)]

    def newton(X, P):
        # X_new = X - G/G'  (G = g(x)*2^(P d), G' = g'(x)*2^(P(d-1)))
        G = 0
        for i in range(d, -1, -1):
            G = G * X + (g[i] << (P * (d - i)))
        Gp = 0
        for i in range(d - 1, -1, -1):
            Gp = Gp * X + (gp[i] << (P * (d - 1 - i)))
        return X - G // Gp
    while P < B:
        X = newton(X, P)
        X <<= P
        P *= 2
        X = newton(X, P)
    X = newton(X, P)
    eps_n = 4
    s_lo = _g_sign_at(g, X - eps_n, P)
    s_hi = _g_sign_at(g, X + eps_n, P)
    assert s_lo != 0 and s_hi != 0 and s_lo != s_hi, 'the sign of g does not change on the two sides of the Newton approximation'
    R_lo = Fr(X - eps_n, 1 << P)
    R_hi = Fr(X + eps_n, 1 << P)
    assert lo0 < R_lo and R_hi < hi0
    F._fast = (R_lo, R_hi, lo0, W0, P)
    base_len = len(F.levels)
    orig_refine = F.refine

    def refine():
        k = len(F.levels)
        if k > P - 8:
            return orig_refine()
        step = W0 / (1 << k)
        j = (R_lo - lo0) // step
        a = lo0 + j * step
        b = a + step
        if not (a <= R_lo and R_hi <= b):
            a -= step
            b += step
        F.levels.append((a, b))
    # the depths already made (0 to 64) are kept as they are; beyond that, from R
    F.refine = refine
    return P
