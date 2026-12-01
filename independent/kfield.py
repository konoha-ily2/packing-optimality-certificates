"""P1k step 1a: exact arithmetic in the field K = Q[x]/(f), and sign decisions by rational intervals.

An independent re-implementation (the existing checking code was not read). Only Python int and fractions.Fraction are used.
f is a monic polynomial with integer coefficients (in cubindod it is P, of degree 32).
An element is held as (a list of d integer coefficients, a positive denominator). Since f is monic, Z[x]/(f) is a ring,
and the remainder modulo f can be taken with the integer coefficients as they are.
"""
from fractions import Fraction as Fr
from math import gcd


# ---------------------------------------------------------------- univariate polynomials (Q coefficients, lowest degree first)
def ptrim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def pderiv(p):
    return [i * p[i] for i in range(1, len(p))]


def pmod(a, b):
    """a mod b with Q coefficients (Fraction)."""
    a = [Fr(c) for c in a]
    b = ptrim([Fr(c) for c in b])
    db = len(b) - 1
    lb = b[-1]
    a = ptrim(a)
    while len(a) - 1 >= db and a:
        c = a[-1] / lb
        sh = len(a) - 1 - db
        for i in range(db + 1):
            a[sh + i] -= c * b[i]
        a = ptrim(a)
    return a


def primitive(p):
    """Turn a polynomial with Q coefficients into an integer primitive polynomial by a positive constant multiple (the sign is kept)."""
    p = [Fr(c) for c in p]
    L = 1
    for c in p:
        L = L * c.denominator // gcd(L, c.denominator)
    q = [int(c * L) for c in p]
    g = 0
    for c in q:
        g = gcd(g, c)
    if g == 0:
        return q
    return [c // g for c in q]


def sturm_seq(f):
    s = [primitive(f), primitive(pderiv(f))]
    while True:
        r = pmod(s[-2], s[-1])
        if not r:
            break
        s.append(primitive([-c for c in r]))
    return s


def peval_fr(p, x):
    v = Fr(0)
    for c in reversed(p):
        v = v * x + c
    return v


def sign_changes(seq, x):
    vals = [peval_fr(p, x) for p in seq]
    vals = [v for v in vals if v != 0]
    return sum(1 for i in range(len(vals) - 1) if (vals[i] > 0) != (vals[i + 1] > 0))


def sign_changes_inf(seq, plus=True):
    vals = []
    for p in seq:
        p = ptrim(p)
        lc = p[-1]
        deg = len(p) - 1
        s = 1 if lc > 0 else -1
        if not plus and deg % 2 == 1:
            s = -s
        vals.append(s)
    return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])


# ---------------------------------------------------------------- the field K
class Field:
    def __init__(self, f, lo, hi):
        f = [int(c) for c in f]
        assert f[-1] == 1, "f must be monic"
        self.f = f
        self.d = len(f) - 1
        d = self.d
        # precompute x^k mod f (k = d .. 2d-2) in integers
        red = {}
        cur = [0] * d
        # x^d = -(f_0 + ... + f_{d-1} x^{d-1})
        cur = [-c for c in f[:d]]
        red[d] = cur
        for k in range(d + 1, 2 * d - 1):
            prev = red[k - 1]
            top = prev[-1]
            nxt = [0] + prev[:-1]
            if top:
                nxt = [nxt[i] - top * f[i] for i in range(d)]
            red[k] = nxt
        self.red = red
        # interval (rational) of the generator. It is used after checking that the sign changes.
        self.lo = Fr(lo)
        self.hi = Fr(hi)
        flo = peval_fr(f, self.lo)
        fhi = peval_fr(f, self.hi)
        assert flo != 0 and fhi != 0 and (flo > 0) != (fhi > 0), "f does not change sign on the interval"
        self._flo_pos = flo > 0
        self.levels = [(self.lo, self.hi)]

    # an element is (tuple(int)*d, den>0)
    def el(self, nums, den=1):
        nums = [int(c) for c in nums] + [0] * (self.d - len(nums))
        return self.norm((nums, int(den)))

    def const(self, q):
        q = Fr(q)
        return self.el([q.numerator], q.denominator)

    def gen(self):
        return self.el([0, 1])

    def norm(self, a):
        nums, den = a
        if den < 0:
            nums = [-c for c in nums]
            den = -den
        g = den
        for c in nums:
            g = gcd(g, c)
            if g == 1:
                break
        if g > 1:
            nums = [c // g for c in nums]
            den //= g
        return (list(nums), den)

    def add(self, a, b):
        (x, dx), (y, dy) = a, b
        if dx == dy:
            return self.norm(([x[i] + y[i] for i in range(self.d)], dx))
        g = gcd(dx, dy)
        mx, my = dy // g, dx // g
        return self.norm(([x[i] * mx + y[i] * my for i in range(self.d)], dx * mx))

    def neg(self, a):
        return ([-c for c in a[0]], a[1])

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def scal(self, a, q):
        q = Fr(q)
        return self.norm(([c * q.numerator for c in a[0]], a[1] * q.denominator))

    def mul(self, a, b):
        x, dx = a
        y, dy = b
        d = self.d
        r = [0] * (2 * d - 1)
        for i, xi in enumerate(x):
            if xi:
                for j, yj in enumerate(y):
                    if yj:
                        r[i + j] += xi * yj
        out = r[:d]
        for k in range(d, 2 * d - 1):
            c = r[k]
            if c:
                rk = self.red[k]
                for i in range(d):
                    out[i] += c * rk[i]
        return self.norm((out, dx * dy))

    def is_zero(self, a):
        return all(c == 0 for c in a[0])

    # ------------------------------------------------ intervals and signs
    def refine(self):
        lo, hi = self.levels[-1]
        m = (lo + hi) / 2
        fm = peval_fr(self.f, m)
        if fm == 0:
            raise RuntimeError("the midpoint is a root (should not happen)")
        if (fm > 0) == self._flo_pos:
            self.levels.append((m, hi))
        else:
            self.levels.append((lo, m))

    def interval_at(self, a, lev):
        """Rational interval enclosing the value of the element a (at the lev-th interval of the generator). The generator is taken to be positive.
        The endpoints are held as integers over a common denominator Dn, and Horner is run with integers only (no rounding)."""
        lo, hi = self.levels[lev]
        assert lo > 0
        Dn = lo.denominator * hi.denominator // gcd(lo.denominator, hi.denominator)
        ln, hn = lo.numerator * (Dn // lo.denominator), hi.numerator * (Dn // hi.denominator)
        nums, den = a
        A = B = 0          # value * Dn^j
        Dp = 1
        for c in reversed(nums):
            cand = (A * ln, A * hn, B * ln, B * hn)
            Dp *= Dn
            A, B = min(cand) + c * Dp, max(cand) + c * Dp
        return Fr(A, Dp * den), Fr(B, Dp * den)

    def _need(self, lev):
        while lev >= len(self.levels):
            self.refine()

    def interval(self, a, width=Fr(1, 2 ** 200)):
        """Interval refined until its width is at most `width`."""
        lev = 64
        while True:
            self._need(lev)
            I = self.interval_at(a, lev)
            if I[1] - I[0] <= width:
                return I
            lev *= 2

    def sign(self, a, maxlev=40000):
        """0 if exactly 0. Otherwise refine until the interval no longer contains 0, and return +-1."""
        if self.is_zero(a):
            return 0
        lev = 64
        while True:
            self._need(lev)
            l, h = self.interval_at(a, lev)
            if l > 0:
                return 1
            if h < 0:
                return -1
            lev *= 2
            if lev > maxlev:
                raise RuntimeError("the sign cannot be decided")
