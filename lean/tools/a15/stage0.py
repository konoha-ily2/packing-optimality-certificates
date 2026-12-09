# A15 stage 0: cheap checks (Python only) of the equality form of tetintet_n02 before putting it into Lean. Design: design notes §6 (S1-S6) (plan/A15_design.md, in the authors' working tree).
# 2026-12-05, written by Claude (Opus 5.5). No third-party review; not a formal proof.
# Conventions (design notes §0 and §2):
#   A field element is "a polynomial in g with integer coefficients (lowest degree first) + a positive denominator". Not reduced modulo Q5.
#   Zero is decided by division by Q5 (remainder 0, integer-coefficient quotient). Signs are decided by integer expressions bounding with powers of the endpoints of an interval for g (denominator 2^bits) (upIv).
#   sympy and floating point are not used for decisions (only for cross-checks and selection).
# The d40x_* modules of pp/global_opt are only imported; the data are only read.
# Usage: python -X utf8 pp/a15/stage0.py [--skip-far] [--skip-xcheck]
import sys, os, json, gzip, time, math, argparse
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
# In the public repository (lean/tools/a15/ there) the data are in certificates/ and the d40x modules in verifier/.
_PUB = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
if os.path.isdir(os.path.join(_PUB, "certificates")) and os.path.isdir(os.path.join(_PUB, "verifier")):
    GO = os.path.join(_PUB, "certificates")
    sys.path.insert(0, os.path.join(_PUB, "verifier"))
else:
    GO = os.path.normpath(os.path.join(HERE, "..", "global_opt"))
    sys.path.insert(0, GO)
try:
    import psutil; psutil.Process().nice(psutil.BELOW_NORMAL_PRIORITY_CLASS)
except Exception:
    pass

T0 = time.time()
RES = {}


def log(*a):
    print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)


class Stop(Exception):
    pass


# ---------------- Univariate integer polynomials (lowest degree first) ----------------
Q5L = [171, -264, -156, 188, 81, 8]          # Q5 [8, 81, 188, −156, −264, 171] from the JSON, lowest degree first


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def up_divmod(a, f=Q5L):
    """a = f·w + r (rational). (w, r) as Fractions."""
    a = [Fr(x) for x in a]
    n = len(f) - 1
    if len(a) <= n:
        return [], trim(a)
    w = [Fr(0)] * (len(a) - n)
    for d in range(len(a) - 1, n - 1, -1):
        t = a[d] / f[n]
        w[d - n] = t
        if t:
            for j in range(n + 1):
                a[d - n + j] -= t * f[j]
    return w, trim(a[:n])


def cof_zero(a):
    """Cofactor: if a is divisible by Q5 with an integer-coefficient quotient, the quotient (List[int]); otherwise None."""
    a = trim(a)
    if not a:
        return []
    w, r = up_divmod(a)
    if r:
        return None
    if any(x.denominator != 1 for x in w):
        return "nonint"
    w = [int(x) for x in w]
    assert up_mul(Q5L, w) == a           # re-check by multiplication (same as Lean's upMul Q5 w == a)
    return w


def up_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def ev_int(a, N, B):
    """a(N/2^B)·2^{B·deg} as an integer (deg = len(a) − 1)."""
    n = len(a) - 1
    return sum(c * N ** i * 2 ** (B * (n - i)) for i, c in enumerate(a))


_GB = {}


def gbracket(bits):
    """Interval [lo, hi]/2^bits for g (integer bisection, no floating point). Q5 has opposite signs at the endpoints."""
    if bits in _GB:
        return _GB[bits]
    lo, hi = 65 * 2 ** bits // 100, 66 * 2 ** bits // 100     # 0.65, 0.66
    slo = ev_int(Q5L, lo, bits); shi = ev_int(Q5L, hi, bits)
    assert slo * shi < 0, "Q5 does not change sign on 0.65-0.66"
    while hi - lo > 1:
        m = (lo + hi) // 2
        sm = ev_int(Q5L, m, bits)
        if sm == 0:
            raise Stop("root of Q5 is a dyadic point")
        if (sm > 0) == (slo > 0):
            lo, slo = m, sm
        else:
            hi = m
    shi = ev_int(Q5L, hi, bits)
    assert slo * shi < 0
    _GB[bits] = (lo, hi)
    return lo, hi


def up_iv(a, bits=200):
    """upIv: a(g) ∈ [L, H]/2^{bits·deg}. Since 0 ≤ g_lo, gⁱ ∈ [g_loⁱ, g_hiⁱ]."""
    a = trim(a)
    if not a:
        return 0, 0, 1
    lo, hi = gbracket(bits)
    n = len(a) - 1
    D = 2 ** bits
    L = H = 0
    for i, c in enumerate(a):
        if c == 0:
            continue
        sc = D ** (n - i)
        pl, ph = lo ** i * sc, hi ** i * sc
        if c > 0:
            L += c * pl; H += c * ph
        else:
            L += c * ph; H += c * pl
    return L, H, D ** n


def up_sign(a, bits=200):
    """Sign (0 via the cofactor, otherwise via upIv). None if undecided."""
    if not trim(a):
        return 0
    L, H, _ = up_iv(a, bits)
    if L > 0:
        return 1
    if H < 0:
        return -1
    return None


def frac_up(lst):
    """List of rational coefficients → (integer UP, positive denominator)."""
    lst = [Fr(x) for x in lst]
    d = 1
    for x in lst:
        d = d * x.denominator // math.gcd(d, x.denominator)
    return trim([int(x * d) for x in lst]), d


def bits_of(x):
    return abs(int(x)).bit_length()


# ---------------- Polynomials in 6 variables (h, k′, p1, p2, p3, g): dict exponent → Fraction ----------------
def P_const(c):
    c = Fr(c)
    return {(0,) * 6: c} if c else {}


def P_var(i):
    e = [0] * 6; e[i] = 1
    return {tuple(e): Fr(1)}


def P_g(lst):
    """Polynomial in g (lowest degree first, rational)."""
    out = {}
    for j, c in enumerate(lst):
        c = Fr(c)
        if c:
            out[(0, 0, 0, 0, 0, j)] = c
    return out


def P_add(*ps):
    out = {}
    for p in ps:
        for m, c in p.items():
            v = out.get(m, 0) + c
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return out


def P_scale(p, c):
    c = Fr(c)
    return {m: v * c for m, v in p.items()} if c else {}


def P_mul(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            out[m] = out.get(m, 0) + c1 * c2
    return {m: v for m, v in out.items() if v}


def P_dot(a, b):
    return P_add(*[P_mul(x, y) for x, y in zip(a, b)])


def P_dotI(w, x):
    return P_add(*[P_scale(y, c) for c, y in zip(w, x)])


def qmulP(p, q):
    w1, x1, y1, z1 = p; w2, x2, y2, z2 = q
    S = lambda *t: P_add(*t)
    N = lambda t: P_scale(t, -1)
    M = P_mul
    return (S(M(w1, w2), N(M(x1, x2)), N(M(y1, y2)), N(M(z1, z2))),
            S(M(w1, x2), M(x1, w2), M(y1, z2), N(M(z1, y2))),
            S(M(w1, y2), N(M(x1, z2)), M(y1, w2), M(z1, x2)),
            S(M(w1, z2), M(x1, y2), N(M(y1, x2)), M(z1, w2)))


def MqP(w, a, b, c):
    M, S, N, sc = P_mul, P_add, (lambda t: P_scale(t, -1)), P_scale
    ww, aa, bb, cc = M(w, w), M(a, a), M(b, b), M(c, c)
    return [[S(ww, aa, N(bb), N(cc)), sc(S(M(a, b), N(M(w, c))), 2), sc(S(M(a, c), M(w, b)), 2)],
            [sc(S(M(a, b), M(w, c)), 2), S(ww, N(aa), bb, N(cc)), sc(S(M(b, c), N(M(w, a))), 2)],
            [sc(S(M(a, c), N(M(w, b))), 2), sc(S(M(b, c), M(w, a)), 2), S(ww, N(aa), N(bb), cc)]]


VT = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
BS = ((-1, -1, -1), (-1, 1, 1), (1, -1, 1), (1, 1, -1))
H_MAX = Fr(3, 8); R0 = Fr(1, 32); BETA = Fr(-25, 32)


# ---------------- Data ----------------
def load_local():
    with gzip.open(os.path.join(GO, "d40x_local.leaves.jsonl.gz"), "rt", encoding="utf-8") as f:
        hd = json.loads(f.readline())
        leaves = [json.loads(s) for s in f]
    return hd, leaves


def far_header():
    with gzip.open(os.path.join(GO, "d40x_far.boxes.jsonl.gz"), "rt", encoding="utf-8") as f:
        return json.loads(f.readline())


# ---------------- S1: constants ----------------
def S1(hd, fh):
    log("S1 constants")
    out = {}
    assert hd["Q5"] == [8, 81, 188, -156, -264, 171]
    lo, hi = gbracket(200)
    out["g_bracket_sign_change"] = ev_int(Q5L, lo, 200) * ev_int(Q5L, hi, 200) < 0
    out["g_lo"] = f"{lo}/2^200"
    S, Sd = frac_up(hd["s0"]); A0, A0d = frac_up(hd["a0"]); A1, A1d = frac_up(hd["a1"])
    out["S_hat"] = dict(num=S, den=Sd)
    # agrees with the formula in design notes §0 (20568 and the coefficients)
    out["S_hat_matches_design"] = (Sd == 20568 and S == [61959, 8343, -50283, -19283, -1880])
    # a0 = (3/2)s₀ − 2, a1 = 1 − s₀ (coefficientwise)
    s0f = [Fr(x) for x in hd["s0"]]
    out["a0_a1_from_s0"] = ([Fr(x) for x in hd["a0"]] == [Fr(3, 2) * s0f[0] - 2] + [Fr(3, 2) * x for x in s0f[1:]]
                            and [Fr(x) for x in hd["a1"]] == [1 - s0f[0]] + [-x for x in s0f[1:]])
    checks = []

    def cmp_le(name, up_a, da, rat, which):
        """which='le': a/da ≤ rat via the sign of (rat·da − a); 'ge': a/da ≥ rat."""
        rat = Fr(rat)
        diff = [-x * rat.denominator for x in up_a]
        diff = diff + [0] * 0
        diff[0] += rat.numerator * da
        if which == "ge":
            diff = [-x for x in diff]
        for b in (200, 400):
            sg = up_sign(diff, b)
            if sg is not None:
                break
        checks.append(dict(name=name, sign=sg, bits=b))
        if sg is None:
            raise Stop(f"S1: sign of {name} undecided even at 2^-400")
        return sg
    cmp_le("s0<=s_hi", S, Sd, fh["s_hi"], "le")
    cmp_le("a0<=a0_hi", A0, A0d, fh["a0_hi"], "le")
    cmp_le("a0>=a0_lo", A0, A0d, fh["a0_lo"], "ge")
    cmp_le("a1<=a1_hi", A1, A1d, fh["a1_hi"], "le")
    cmp_le("a1>=a1_lo", A1, A1d, fh["a1_lo"], "ge")
    cmp_le("S_hat>=1.9535", S, Sd, Fr(19535, 10000), "ge")
    cmp_le("S_hat<=1.9536", S, Sd, Fr(19536, 10000), "le")
    # the 28 centre components lie in the recorded intervals
    fc = {c[0]: c for c in fh["centers"]}
    ncen = 0
    for nm, side, comps, kind in hd["centers"]:
        for j, comp in enumerate(comps):
            U, Ud = frac_up(comp)
            lo_, hi_ = fc[nm][2][j]
            if not U:   # 0 (a component of T_C)
                ok = Fr(lo_) <= 0 <= Fr(hi_)
                checks.append(dict(name=f"{nm}[{j}] rational", sign=1 if ok else -1, bits=0))
            else:
                cmp_le(f"{nm}[{j}]>=lo", U, Ud, lo_, "ge")
                cmp_le(f"{nm}[{j}]<=hi", U, Ud, hi_, "le")
            ncen += 1
    out["n_center_components"] = ncen
    # P(Ŝ)·20568⁵ = Q5·W
    PM = [19, 231, -1296, 2528, -2112, 576]       # S0_MINPOLY, lowest degree first
    acc = []
    Spow = [1]
    for i in range(6):
        term = [c * PM[i] * Sd ** (5 - i) for c in Spow]
        acc = [a + b for a, b in zip(acc + [0] * (len(term) - len(acc)), term + [0] * (len(acc) - len(term)))]
        Spow = up_mul(Spow, S)
    W = cof_zero(acc)
    out["P_of_S_cofactor"] = None if W is None or W == "nonint" else dict(deg=len(W) - 1, maxbits=max(bits_of(x) for x in W))
    if W is None or W == "nonint":
        raise Stop("S1: P(Ŝ)·20568⁵ is not divisible by Q5")
    out["checks_total"] = len(checks)
    out["checks_true"] = sum(1 for c in checks if c["sign"] in (0, 1))
    out["checks_equal"] = [c["name"] for c in checks if c["sign"] == 0]
    out["checks_bits400"] = [c["name"] for c in checks if c["bits"] == 400]
    bad = [c for c in checks if c["sign"] not in (0, 1)]
    out["checks_false"] = bad
    out["pass"] = out["g_bracket_sign_change"] and out["S_hat_matches_design"] and out["a0_a1_from_s0"] and not bad
    log("S1", {k: v for k, v in out.items() if k not in ("S_hat",)})
    if bad:
        raise Stop(f"S1: false comparison {bad}")
    return out


# ---------------- Exact polynomials of the candidates (6 variables, not reduced modulo Q5) ----------------
class CenX:
    def __init__(self, nm, side, comps, kind, hd):
        self.name, self.side, self.kind = nm, side, kind
        self.tube = kind == "tube"
        q = [P_g([Fr(x) for x in comp]) for comp in comps]
        qq = qmulP(q, (P_const(1), P_var(2), P_var(3), P_var(4)))
        self.M = MqP(*qq)
        self.Q = P_add(*[P_mul(t, t) for t in qq])
        h, k = P_var(0), P_var(1)
        one = P_const(1)
        if side == "A":
            self.n = [P_add(one, P_scale(h, -1)), P_add(one, P_scale(h, -1), P_scale(k, -1)), one]
        else:
            self.n = [P_add(one, P_scale(h, -1)), P_add(P_const(-1), h, k), one]
        a0 = P_g([Fr(x) for x in hd["a0"]]); a1 = P_g([Fr(x) for x in hd["a1"]])
        kap = P_add(a0, P_mul(a1, h), P_scale(k, BETA))
        self.kap = P_scale(kap, -1) if side == "A" else kap
        self.s = P_g([Fr(x) for x in hd["s0"]])
        self.sQ = P_mul(self.s, self.Q)
        self.kQ = P_mul(self.kap, self.Q)
        self.Mv = [[P_dotI([Fr(VT[v][j], 2) for j in range(3)], self.M[i]) for i in range(3)] for v in range(4)]
        self.wts = [P_dotI([BS[2][i] - BS[f][i] for i in range(3)], self.n) for f in range(4)]
        self.nb2 = P_dotI(BS[2], self.n)

    def cand_poly(self, ck):
        typ, mu, top, vs = ck
        if typ == "S":
            e = P_add(*[P_dotI(BS[f], self.Mv[vs[f]]) for f in range(4)], P_scale(self.sQ, -2))
        else:
            fs = [f for f in range(4) if not (mu == 0 and f == 2)]
            e = P_dot(self.n, self.Mv[top])
            for f in fs:
                e = P_add(e, P_scale(P_mul(P_add(self.wts[f], P_const(mu)), P_dotI(BS[f], self.Mv[vs[f]])), Fr(1, 4)))
            e = P_add(e, P_scale(P_mul(P_add(P_scale(self.nb2, Fr(1, 2)), P_const(Fr(mu, 2))), self.sQ), -1), self.kQ)
        return e


def zdeg(tube, m):
    return (m[1] + m[2] + m[3] + m[4]) if tube else sum(m[:5])


def split_key(tube, m):
    dz = zdeg(tube, m)
    if tube:
        return (m[0], dz - 1, m[1], m[2], m[3], m[4])
    return (dz - 1, m[0], m[1], m[2], m[3], m[4])


def build_cands(hd, leaves):
    cens = {c[0]: CenX(*c, hd) for c in hd["centers"]}
    keys = {}
    for r in leaves:
        keys.setdefault((r["c"], json.dumps(r["cand"])), r["cand"])
    cands = {}
    for (nm, ks), ck in sorted(keys.items()):
        cen = cens[nm]
        P = cen.cand_poly(ck)
        # to integer coefficients (T_c = lcm of the denominators)
        T = 1
        for v in P.values():
            T = T * v.denominator // math.gcd(T, v.denominator)
        coef = {}
        for m, v in P.items():
            coef.setdefault(m[:5], {})[m[5]] = int(v * T)
        A = {}
        for m5, dct in coef.items():
            A[m5] = trim([dct.get(j, 0) for j in range(max(dct) + 1)])
        cands[(nm, ks)] = dict(cen=nm, tube=cen.tube, ck=ck, T=T, A=A, nterms6=len(P), P=P)
    return cens, cands


def xcheck(cands):
    """Cross-check only: whether it agrees coefficientwise with d40x_local (sympy expressions reduced modulo K) after reduction modulo Q5."""
    import d40x_local as XL
    from d40x_common import KE
    cens = {c.name: c for c in XL.build_centers()}
    nbad = 0
    for (nm, ks), c in cands.items():
        cen = cens[nm]
        idx = {json.dumps(XL.cand_key(cc)): i for i, cc in enumerate(cen.cands)}
        theirs = cen.cands[idx[ks]]["P"]
        mine = {}
        for m, v in c["P"].items():
            mine.setdefault(m[:5], {})[m[5]] = v
        mk = {}
        for m5, dct in mine.items():
            e = KE([dct.get(j, Fr(0)) for j in range(max(max(dct) + 1, 6))])
            if not e.is_zero():
                mk[m5] = e
        if set(mk) != set(theirs) or any(mk[m] != theirs[m] for m in mk):
            nbad += 1
    return nbad


# ---------------- S2, S3: classification of the degree-0 terms and the substitute items ----------------
GB = 200


def classify_and_proxy(c, lam_bits):
    """For each monomial of candidate c: degree 0 is (Z)/(P), ζ-degree ≥ 1 is by intervals. Returns the substitute items (e0', Λ', E, s)."""
    tube = c["tube"]; T = c["T"]
    info = dict(e0={}, nZ=0, nP=0, nNone=0, nonint=0)
    vals = {}
    for m, a in c["A"].items():
        L, H, D = up_iv(a, GB)
        vals[m] = (L, H, D)
    # scale s: chosen so that the largest value of the monomials of Λ is about 2^lam_bits
    mx = 0
    for m, (L, H, D) in vals.items():
        if zdeg(tube, m) >= 1:
            mx = max(mx, max(abs(L), abs(H)).bit_length() - D.bit_length() + 1)
    s = mx - lam_bits
    e0p = {}; lamp = {}; E = 0; cof = []
    for m, a in c["A"].items():
        L, H, D = vals[m]
        den = D * 2 ** s if s >= 0 else D
        mulL = 1 if s >= 0 else 2 ** (-s)
        if zdeg(tube, m) == 0:
            w = cof_zero(a)
            if w == "nonint":
                info["nonint"] += 1; w = None
            if w is not None:
                info["nZ"] += 1; info["e0"][str(m)] = "Z"
                if w:
                    cof.append((len(w) - 1, max(bits_of(x) for x in w)))
                continue
            # (P): |a/T| > 2^-60 by intervals
            if L * 2 ** 60 > D * T:
                sg = 1
            elif H * 2 ** 60 < -D * T:
                sg = -1
            else:
                sg = None
            if sg is None:
                info["nNone"] += 1; info["e0"][str(m)] = "?"
            else:
                info["nP"] += 1; info["e0"][str(m)] = "P+" if sg > 0 else "P-"
            mid = (L * mulL) // den
            if mid:
                e0p[m] = mid
        else:
            mid = (L * mulL) // den
            hi_ = -((-H * mulL) // den)
            rad = hi_ - mid
            assert rad >= 0
            k = split_key(tube, m)
            lamp[k] = lamp.get(k, 0) + mid
            E += rad
    z6 = (0,) * 6
    lamp[z6] = lamp.get(z6, 0) - E
    lamp = {k: v for k, v in lamp.items() if v}
    return dict(s=s, E=E, e0=e0p, lam=lamp, info=info, cof=cof)


def e0_ok(du, tube, e0, lo, hi):
    """Same formula as D40.e0Ok."""
    if tube:
        if not all(m[0] <= 1 for m in e0):
            return False
        c0 = sum(v for m, v in e0.items() if m[0] == 0)
        c1 = sum(v for m, v in e0.items() if m[0] == 1)
        return c0 * du + c1 * lo[0] >= 0 and c0 * du + c1 * hi[0] >= 0
    if not all(sum(m) == 0 for m in e0):
        return False
    return sum(e0.values()) >= 0


def shift_lb(du, Hp, lo, hi):
    """Same formula as D40.shiftLb (lower bound of DU^Hd·Λ on [−1,1]⁶)."""
    Cc = [(l + h) // 2 for l, h in zip(lo, hi)]
    W = [(h - l) // 2 for l, h in zip(lo, hi)]
    nv = len(lo)
    Hd = max((sum(m) for m in Hp), default=0)
    pw = {}

    def expo(i, e):
        key = (i, e)
        if key not in pw:
            pw[key] = [(j, math.comb(e, j) * Cc[i] ** (e - j) * W[i] ** j) for j in range(e + 1)]
        return pw[key]
    S = {}
    for m, cf in Hp.items():
        terms = [((), cf * du ** (Hd - sum(m)))]
        for i in range(nv):
            e = m[i]
            if e == 0:
                terms = [(t + (0,), v) for t, v in terms]
            else:
                ex = expo(i, e)
                terms = [(t + (j,), v * cj) for t, v in terms for j, cj in ex if cj]
        for t, v in terms:
            S[t] = S.get(t, 0) + v
    acc = 0
    for t, v in S.items():
        if v == 0:
            continue
        if all(x == 0 for x in t):
            acc += v
        elif all(x % 2 == 0 for x in t):
            acc += min(0, v)
        else:
            acc -= abs(v)
    return acc


def S2_S3(hd, leaves, cands, lam_bits):
    log(f"S2, S3 (scale 2^{lam_bits})")
    proxies = {key: classify_and_proxy(c, lam_bits) for key, c in cands.items()}
    s2 = dict(n_cands=len(cands), n_e0_coeffs=0, Z=0, P=0, neither=0, nonint_cofactor=0, by_center={})
    for key, p in proxies.items():
        i = p["info"]
        s2["n_e0_coeffs"] += i["nZ"] + i["nP"] + i["nNone"]
        s2["Z"] += i["nZ"]; s2["P"] += i["nP"]; s2["neither"] += i["nNone"]; s2["nonint_cofactor"] += i["nonint"]
        bc = s2["by_center"].setdefault(key[0], dict(cands=0, allZ=0, someP=0))
        bc["cands"] += 1
        if i["nP"] == 0 and i["nNone"] == 0:
            bc["allZ"] += 1
        else:
            bc["someP"] += 1
    # DU: twice the denominator of the leaf coordinates
    md = 1
    for r in leaves:
        for x in r["lo"] + r["hi"]:
            md = max(md, Fr(x).denominator)
    DU = 2 * md
    s2["DU"] = DU
    # leaves of §5 item 6 (exact degree-0 term exactly 0 at an endpoint but not identically 0), and e0Ok of the substitute items
    sec56 = []; e0fail = []; lamfail = []; margins = []
    t1 = time.time()
    for idx, r in enumerate(leaves):
        key = (r["c"], json.dumps(r["cand"]))
        c = cands[key]; p = proxies[key]
        lo = [int(Fr(x) * DU) for x in r["lo"]]; hi = [int(Fr(x) * DU) for x in r["hi"]]
        assert all((h - l) % 2 == 0 and l <= h for l, h in zip(lo, hi))
        if c["tube"]:
            A0 = c["A"].get((0, 0, 0, 0, 0), []); A1 = c["A"].get((1, 0, 0, 0, 0), [])
            zid = (not A0 or cof_zero(A0) not in (None, "nonint")) and (not A1 or cof_zero(A1) not in (None, "nonint"))
            if not zid:
                for u in (lo[0], hi[0]):
                    n_ = max(len(A0), len(A1))
                    v = [(A0[j] if j < len(A0) else 0) * DU + (A1[j] if j < len(A1) else 0) * u for j in range(n_)]
                    w = cof_zero(v)
                    if w is not None and w != "nonint":
                        sec56.append(dict(i=idx, c=r["c"], u=u)); break
        if not e0_ok(DU, c["tube"], p["e0"], lo, hi):
            e0fail.append(idx); continue
        lb = shift_lb(DU, p["lam"], lo, hi)
        if lb <= 0:
            lamfail.append(idx)
        if idx % 3000 == 0:
            log(f"  leaf {idx}/{len(leaves)} ({time.time()-t1:.0f} s), e0 failed {len(e0fail)}, Λ failed {len(lamfail)}")
    s2["sec5_6_leaves"] = len(sec56)
    s2["sec5_6_sample"] = sec56[:10]
    s3 = dict(lam_bits=lam_bits, leaves=len(leaves), e0_fail=len(e0fail), lam_fail=len(lamfail),
              fail_where=[dict(i=i, c=leaves[i]["c"], lo=leaves[i]["lo"], hi=leaves[i]["hi"], cand=leaves[i]["cand"])
                          for i in (e0fail + lamfail)[:60]],
              sec=round(time.time() - t1, 1))
    nf = {}
    for i in e0fail + lamfail:
        nf[leaves[i]["c"]] = nf.get(leaves[i]["c"], 0) + 1
    s3["fail_by_center"] = nf
    s3["accepted"] = len(leaves) - len(e0fail) - len(lamfail)
    log("S2", {k: v for k, v in s2.items() if k != "sec5_6_sample"})
    log("S3", {k: v for k, v in s3.items() if k != "fail_where"})
    return s2, s3, proxies, DU


# ---------------- S4: far region ----------------
def qmul_int(p, q):
    w1, x1, y1, z1 = p; w2, x2, y2, z2 = q
    return (w1*w2 - x1*x2 - y1*y2 - z1*z2, w1*x2 + x1*w2 + y1*z2 - z1*y2,
            w1*y2 - x1*z2 + y1*w2 + z1*x2, w1*z2 + x1*y2 - y1*x2 + z1*w2)


def r_in_cube_iv(DEN, ch, lo, hi, qlo, qhi):
    """rInCubeIv of design §3.2: w = q̄_c ⊗ v is linear in q_c. For each inequality, the lower end of the linear form on the bad side of the interval.
    qlo, qhi are integers (common denominator). R0 = 1/32."""
    verts = []
    for a in (lo[0], hi[0]):
        for b in (lo[1], hi[1]):
            for c in (lo[2], hi[2]):
                v = [a, b, c]; v.insert(ch, DEN); verts.append(v)

    def lb(cf):
        return sum(min(c * l, c * h) for c, l, h in zip(cf, qlo, qhi))
    for sg in (1, -1):
        ok = True
        for v in verts:
            # coefficient of component j of q_c in w_i
            W = [[0] * 4 for _ in range(4)]
            for j in range(4):
                e = [0, 0, 0, 0]; e[j] = 1
                w = qmul_int((e[0], -e[1], -e[2], -e[3]), v)
                for i in range(4):
                    W[i][j] = w[i]
            w0 = [sg * x for x in W[0]]
            if not lb(w0) > 0:
                ok = False; break
            for i in (1, 2, 3):
                if not (lb([a - 32 * b for a, b in zip(w0, W[i])]) >= 0 and lb([a + 32 * b for a, b in zip(w0, W[i])]) >= 0):
                    ok = False; break
            if not ok:
                break
        if ok:
            return True
    return False


def S4(fh):
    log("S4 far region")
    out = {}
    QD = 2 ** 100
    cen = {}
    for nm, sd, comps, kind in fh["centers"]:
        ql = [int(Fr(a) * QD) for a, b in comps]; qh = [int(Fr(b) * QD) for a, b in comps]
        assert all(Fr(a) * QD == x for (a, b), x in zip(comps, ql)) and all(Fr(b) * QD == x for (a, b), x in zip(comps, qh))
        cen[nm] = (ql, qh)
    DEN = fh["DEN"]
    nL = 0; badL = []
    with gzip.open(os.path.join(GO, "d40x_far.boxes.jsonl.gz"), "rt", encoding="utf-8") as f:
        f.readline()
        for s in f:
            r = json.loads(s)
            if r["kind"] == "out":
                continue
            for rc in r["recs"]:
                for lf in rc["leaves"]:
                    if lf[3] == "L":
                        nL += 1
                        ql, qh = cen[lf[4]]
                        if not r_in_cube_iv(DEN, lf[0], lf[1], lf[2], ql, qh):
                            badL.append([r["lo"], r["hi"], rc["side"], lf[:3], lf[4]])
    out["L_leaves"] = nL; out["L_bad_rInCubeIv"] = len(badL); out["L_bad_sample"] = badL[:5]
    log("S4 L leaves", nL, "failed", len(badL))
    if badL:
        raise Stop(f"S4: {len(badL)} L leaves fail rInCubeIv")
    # accept/discard/L decisions and the cover tree: d40x_far.replay (constants of PA, PB from the header row, exact rationals)
    import d40x_far as XF
    t1 = time.time()
    cnt = XF.replay(os.path.join(GO, "d40x_far"))
    out["replay"] = dict(cnt); out["replay_sec"] = round(time.time() - t1, 1)
    out["pass"] = cnt["bad"] == 0 and not badL
    return out


# ---------------- S5: upper bound ----------------
def S5(hd):
    log("S5 upper bound")
    import numpy as np
    # field elements are (list of rational coefficients, lowest degree first). Comparison is by the sign of "the integer UP after multiplying by a positive number"
    def fadd(*xs):
        n = max(len(x) for x in xs)
        return [sum((x[j] if j < len(x) else 0) for x in xs) for j in range(n)]

    def fmul(a, b):
        out = [Fr(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out

    def fsc(a, c):
        return [x * c for x in a]

    def fl(a, g=0.6538775063181558):
        return float(sum(float(x) * g ** j for j, x in enumerate(a)))
    q = [[Fr(x) for x in comp] for comp in hd["centers"][0][2]]   # T_S (the fixed piece of side A)
    assert hd["centers"][0][0] == "T_S"
    w, a, b, c = q
    M = [[fadd(fmul(w, w), fmul(a, a), fsc(fmul(b, b), -1), fsc(fmul(c, c), -1)), fsc(fadd(fmul(a, b), fsc(fmul(w, c), -1)), 2), fsc(fadd(fmul(a, c), fmul(w, b)), 2)],
         [fsc(fadd(fmul(a, b), fmul(w, c)), 2), fadd(fmul(w, w), fsc(fmul(a, a), -1), fmul(b, b), fsc(fmul(c, c), -1)), fsc(fadd(fmul(b, c), fsc(fmul(w, a), -1)), 2)],
         [fsc(fadd(fmul(a, c), fsc(fmul(w, b), -1)), 2), fsc(fadd(fmul(b, c), fmul(w, a)), 2), fadd(fmul(w, w), fsc(fmul(a, a), -1), fsc(fmul(b, b), -1), fmul(c, c))]]
    Q = fadd(fmul(w, w), fmul(a, a), fmul(b, b), fmul(c, c))
    sgQ = up_sign(frac_up(Q)[0])
    assert sgQ == 1, "|q|² > 0"
    S = [Fr(x) for x in hd["s0"]]
    one = [Fr(1)]
    I3 = [[one if i == j else [Fr(0)] for j in range(3)] for i in range(3)]
    rows = []

    def sign_of(x, name):
        U, _ = frac_up(x)
        W = cof_zero(U) if U else []
        if W is not None and W != "nonint":
            rows.append(dict(name=name, sign=0, cof=(len(W) - 1, max((bits_of(t) for t in W), default=0)))); return 0
        sg = up_sign(U, 200) or up_sign(U, 400)
        rows.append(dict(name=name, sign=sg, f=fl(x))); return sg

    def piece(Mx, Qx):
        """Piece with rotation Mx/Qx: Hnum_f = max_v b_f·Mx·VT_v (H_f after ÷2Qx), vertex of T t = Tk/(Dd·Qx)."""
        Hn = []
        for f in range(4):
            vals = [fadd(*[fsc(Mx[i][j], BS[f][i] * VT[v][j]) for i in range(3) for j in range(3)]) for v in range(4)]
            best = max(range(4), key=lambda v: fl(vals[v]))
            for v in range(4):
                if v != best:   # the chosen vertex is not smaller than the others (in the numerators, before dividing by Q > 0)
                    d = fadd(vals[best], fsc(vals[v], -1))
                    U, _ = frac_up(d)
                    sg = 0 if (not U or cof_zero(U) not in (None, "nonint")) else up_sign(U)
                    assert sg in (0, 1), "choice of H"
            Hn.append(vals[best])
        verts = []
        for drop in range(4):
            fs = [f for f in range(4) if f != drop]
            A = [list(BS[f]) for f in fs]
            # rhs_f·(2·Qx) = s·Qx − Hn_f
            rhs = [fadd(fmul(S, Qx), fsc(Hn[f], -1)) for f in fs]
            d = int(np.round(np.linalg.det(np.array(A, float))))
            Tk = []
            for k in range(3):
                Mk = [[(rhs[i] if j == k else [Fr(A[i][j])]) for j in range(3)] for i in range(3)]
                det = fadd(fmul(Mk[0][0], fadd(fmul(Mk[1][1], Mk[2][2]), fsc(fmul(Mk[1][2], Mk[2][1]), -1))),
                           fsc(fmul(Mk[0][1], fadd(fmul(Mk[1][0], Mk[2][2]), fsc(fmul(Mk[1][2], Mk[2][0]), -1))), -1),
                           fmul(Mk[0][2], fadd(fmul(Mk[1][0], Mk[2][1]), fsc(fmul(Mk[1][1], Mk[2][0]), -1))))
                Tk.append(fsc(det, Fr(1, 2 * d)))     # t_k·Qx
            verts.append(Tk)
        return verts
    hh = Fr(1, 100)
    n = [1 - hh, 1 - hh, Fr(1)]
    V1 = piece(M, Q); V2 = piece(I3, one)
    ndot = lambda t: fadd(*[fsc(t[i], n[i]) for i in range(3)])
    t1 = min(V1, key=lambda t: fl(ndot(t)) / fl(Q)); t2 = max(V2, key=lambda t: fl(ndot(t)))
    # piece vertices ×Qx: P1_v·Q = M·VT_v/2 + t1Q, P2_v = VT_v/2 + t2
    P1 = [[fadd(*[fsc(M[i][j], Fr(VT[v][j], 2)) for j in range(3)], t1[i]) for i in range(3)] for v in range(4)]
    P2 = [[fadd([Fr(VT[v][i], 2)], t2[i]) for i in range(3)] for v in range(4)]
    for v in range(4):
        for f in range(4):
            sign_of(fadd(*[fsc(P1[v][i], BS[f][i]) for i in range(3)], fsc(fmul(S, Q), Fr(-1, 2))), f"P1 v{v} f{f}")
            sign_of(fadd(*[fsc(P2[v][i], BS[f][i]) for i in range(3)], fsc(S, Fr(-1, 2))), f"P2 v{v} f{f}")
    for i in range(4):
        for j in range(4):
            sign_of(fadd(ndot(P1[i]), fsc(fmul(Q, ndot(P2[j])), -1)), f"sep {i},{j}")
    cont = rows[:32]; sep = rows[32:]
    out = dict(container=dict(zero=sum(r["sign"] == 0 for r in cont), neg=sum(r["sign"] == -1 for r in cont),
                              pos=sum(r["sign"] == 1 for r in cont), unknown=sum(r["sign"] is None for r in cont)),
               separate=dict(zero=sum(r["sign"] == 0 for r in sep), neg=sum(r["sign"] == -1 for r in sep),
                             pos=sum(r["sign"] == 1 for r in sep), unknown=sum(r["sign"] is None for r in sep)),
               cof_max=max([r["cof"] for r in rows if "cof" in r], default=None),
               Q_deg=len(Q) - 1)
    out["pass"] = out["container"]["pos"] == 0 and out["container"]["unknown"] == 0 and out["separate"]["pos"] == 0 and out["separate"]["unknown"] == 0
    log("S5", out)
    if not out["pass"]:
        raise Stop(f"S5: row of unknown sign or positive row {out}")
    return out


# ---------------- S6: sizes ----------------
def S6(cands, proxies):
    mid_bits = 0; lamE_bits = 0; A_bits = 0; n6 = 0; gdeg = 0; cof = (0, 0); scl = []
    for key, c in cands.items():
        p = proxies[key]
        for v in list(p["e0"].values()) + list(p["lam"].values()):
            mid_bits = max(mid_bits, bits_of(v))
        for a in c["A"].values():
            A_bits = max(A_bits, max(bits_of(x) for x in a)); gdeg = max(gdeg, len(a) - 1)
        n6 = max(n6, c["nterms6"])
        for cc in p["cof"]:
            cof = max(cof, cc)
        scl.append(p["s"])
    return dict(proxy_coef_maxbits=mid_bits, locPX_coef_maxbits=A_bits, locPX_gdeg_max=gdeg, locPX_terms6_max=n6,
                cofactor_max_deg_bits=cof, scale_s_min=min(scl), scale_s_max=max(scl))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-far", action="store_true"); ap.add_argument("--skip-xcheck", action="store_true")
    ap.add_argument("--out", default=os.path.join(HERE, "stage0.json"))
    a = ap.parse_args()
    status = "pass"
    try:
        hd, leaves = load_local(); fh = far_header()
        log(f"leaves {len(leaves)}")
        RES["S1"] = S1(hd, fh)
        cens, cands = build_cands(hd, leaves)
        log(f"built {len(cands)} candidates")
        if not a.skip_xcheck:
            nb = xcheck(cands)
            RES["xcheck_vs_d40x_local_mismatch"] = nb
            log("cross-check (coefficientwise with d40x_local after reduction modulo Q5): mismatches", nb)
            if nb:
                raise Stop(f"candidate expressions disagree with d40x_local in {nb} places")
        s2, s3, proxies, DU = S2_S3(hd, leaves, cands, 100)
        RES["S2"] = s2; RES["S3"] = s3
        if s2["neither"] or s2["nonint_cofactor"]:
            raise Stop(f"S2: coefficients neither (Z) nor (P) {s2['neither']}, non-integer cofactors {s2['nonint_cofactor']}")
        if s2["sec5_6_leaves"] > 20:
            raise Stop(f"S2: {s2['sec5_6_leaves']} leaves of §5 item 6")
        nf = s3["e0_fail"] + s3["lam_fail"]
        if nf > 50:
            s2b, s3b, proxies, DU = S2_S3(hd, leaves, cands, 160)
            RES["S3_160"] = s3b
            if s3b["e0_fail"] + s3b["lam_fail"] > 50:
                raise Stop(f"S3: leaves not accepted even at scale 2^160 {s3b['e0_fail'] + s3b['lam_fail']}")
        RES["S6"] = S6(cands, proxies)
        log("S6", RES["S6"])
        if RES["S6"]["proxy_coef_maxbits"] > 1500:
            raise Stop("S6: coefficients of the substitute items exceed 1,500 bits")
        RES["S5"] = S5(hd)
        if not a.skip_far:
            RES["S4"] = S4(fh)
    except Stop as e:
        status = f"stop: {e}"
        log("aborted", e)
    RES["status"] = status
    RES["sec"] = round(time.time() - T0, 1)
    json.dump(RES, open(a.out, "w", encoding="utf-8"), ensure_ascii=False, indent=1, default=str)
    print(f"== stage0 {status} ({RES['sec']} s)", flush=True)


if __name__ == "__main__":
    main()
