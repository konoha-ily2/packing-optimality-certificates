# -*- coding: utf-8 -*-
# RD2c stage 1 (2026-11-29, written by Claude (Opus 5.5); arguments, code and tests were written by Claude with no third-party review;
# this is not a formal proof): far region of the tetrahedron cases of D28 (icointet, cubintet, selected by --prob) with an acceptance
# test that mixes the vertices v0, v_f with weights affine in the box coordinates (rule Ca), and its R trees.
# d28_far.py and d28_common.py are not changed (the n boxes and k_N are those of an existing far record; only the R trees are new).
#
# Acceptance (the G at the top of d28_far.py, mixed): box coordinates s = (sx, sy, s1, s2, s3) ∈ [−1,1]^5 (two for n, three for R),
#   slots σ ∈ {0 (direction n), f ≠ top (container faces)}, weights β_σv(s) = (a_σv0 + Σ_k a_σvk s_k)/QA. Conditions (in integers):
#   Σ_v a_σv0 = QA, Σ_v a_σvk = 0 (k = 1..5), a_σv0 ≥ Σ_k |a_σvk|. Then β_σv ≥ 0 and Σ_v β_σv = 1 at every point of the box.
#   G = n·R(Σ_v β_0v v) + ¼Σ_{f≠top} w_f(n) b_f·R(Σ_v β_fv v) − c*·m(n) − κ(n).
#   The lower bound of G·N·QA (degree 4 in s) is the one of the coefficients expanded at the centre (d28_common.lower_bound, same enclosures of √).
# Soundness (pointwise): at a fixed point of the box the β are numbers with β ≥ 0, Σ = 1; h_{RK}(u) = max_v u·Rv ≥ u·R(Σβ_v v) and
#   w_f(n) ≥ 0 (on D_n), so G ≤ F(n, R) − κ(n). If β is the indicator of one vertex, G is that of d28_far.py (this test is more general).
#   The Lean proof of the same statement is PackLean/Formal/TetFarKM.lean (box_lowM, far_certM).
# Order of the tests: L (to the local lemma) → D (discard, as in d28_far.py) → the test of d28_far.py (one vertex per slot, exact) →
#   mixed test (β proposed by a floating-point LP, rounded to integers, checked exactly) → split. Every acceptance is an integer test
#   (only with --float does the LP value accept; such records are refused by replay).
#
# Usage:
#   python -X utf8 d28_tetmix.py run --prob icointet [--sample 8] [--name NAME] [--procs 1]
#   python -X utf8 d28_tetmix.py replay --prob icointet --name NAME
#   on the n tree of width 1/4: run --prob icointet --tree d28_icointet_far_w4 --name d28_icointet_far_w4m
import os, sys, json, gzip, time, math, argparse, itertools
from fractions import Fraction as Fr
if "--prob" in sys.argv:
    os.environ["D28_PROB"] = sys.argv[sys.argv.index("--prob") + 1]
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
os.chdir(HERE)
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import d28_common as C
from d28_common import FE, need, DEN, NDEN, CTX5
import d28_far as DF

try:
    import psutil; psutil.Process().nice(psutil.BELOW_NORMAL_PRIORITY_CLASS)
except Exception:
    pass

QA = 2 ** 40
KCAND = 5                      # vertex candidates per slot (largest value at the centre first)
NVAR = 5                       # s = (sx, sy, s1, s2, s3)
SLOTS = [None] + [f for f in range(4) if f != C.BTOP]     # None = direction n
MONS = [m for d in range(5) for m in itertools.product(range(d + 1), repeat=NVAR) if sum(m) == d]
MIDX = {m: i for i, m in enumerate(MONS)}; NM = len(MONS)
KIND = np.array([0 if sum(m) == 0 else (1 if all(e % 2 == 0 for e in m) else 2) for m in MONS])
SH = [np.array([MIDX.get(tuple(e + (1 if i == k else 0) for i, e in enumerate(m)), -1) for m in MONS]) for k in range(NVAR)]
LPOPT = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)


def times_s(V, k):
    out = np.zeros_like(V); idx = SH[k]; ok = idx >= 0
    need(not V[..., ~ok].any(), "degree overflow")
    out[..., idx[ok]] = V[..., ok]
    return out


def _Rt(q):
    w, x, y, z = q
    return np.array([[w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
                     [2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)],
                     [2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z]])


E4 = np.eye(4); MR = np.zeros((3, 3, 4, 4))
for _i in range(4):
    for _j in range(4):
        MR[:, :, _i, _j] = (_Rt(E4[_i] + E4[_j]) - _Rt(E4[_i]) - _Rt(E4[_j])) / 2
MRV = np.einsum('ijab,vj->viab', MR, C.VF)          # quadratic form of (R̃ v)_i


def shift_q(M, ch, cen, W):
    """q^T M q (q = (u, 1) in chart ch, u = cen + W·(s1, s2, s3)) as a polynomial in s (coefficient vector)."""
    idx = [i for i in range(4) if i != ch]
    q0 = np.array(C.q_of(ch, cen), float); Mq = M @ q0
    out = np.zeros(M.shape[:-2] + (NM,))
    out[..., 0] = np.einsum('...i,i->...', Mq, q0)
    for k in range(3):
        out[..., MIDX[tuple(1 if i == 2 + k else 0 for i in range(NVAR))]] = 2 * W[k] * Mq[..., idx[k]]
    for k in range(3):
        for l in range(k, 3):
            mon = tuple((1 if i == 2 + k else 0) + (1 if i == 2 + l else 0) for i in range(NVAR))
            out[..., MIDX[mon]] = (1 if k == l else 2) * W[k] * W[l] * M[..., idx[k], idx[l]]
    return out


class NBoxF:
    def __init__(self, nlo, nhi, k):
        self.xc = (nlo[0] + nhi[0]) / 2 / NDEN; self.wx = (nhi[0] - nlo[0]) / 2 / NDEN
        self.yc = (nlo[1] + nhi[1]) / 2 / NDEN; self.wy = (nhi[1] - nlo[1]) / 2 / NDEN
        self.k = float(k)
        self.nf = np.array([self.xc, self.yc, 1.0])

    def mulaff(self, P, a):
        """(a·n)·P (a: three coefficients, n = (x, y, 1), x = xc + wx·sx, y = yc + wy·sy)."""
        c0 = a[0] * self.xc + a[1] * self.yc + a[2]
        return c0 * P + a[0] * self.wx * times_s(P, 0) + a[1] * self.wy * times_s(P, 1)


def float_lp(nbf, ch, lo, hi, Rf):
    """Returns (candidates [vertices per slot], coefficients a[slot, candidate, 6], LP value) or None."""
    cen = [(l + h) / 2 / DEN for l, h in zip(lo, hi)]; W = [(h - l) / 2 / DEN for l, h in zip(lo, hi)]
    RVq = shift_q(MRV, ch, cen, W)                 # (v, i, NM)
    Nq = shift_q(np.eye(4), ch, cen, W)
    RV = C.VF @ Rf.T
    btop = C.BF[C.BTOP]
    cands, polys = [], []
    for sl in SLOTS:
        vals = RV @ (nbf.nf if sl is None else C.BF[sl])
        vs = [int(v) for v in np.argsort(-vals)[:KCAND]]
        cands.append(vs)
        ps = []
        for v in vs:
            if sl is None:
                P = nbf.mulaff(RVq[v, 0], (1, 0, 0)) + nbf.mulaff(RVq[v, 1], (0, 1, 0)) + RVq[v, 2]
            else:
                bv = np.einsum('i,im->m', C.BF[sl], RVq[v])
                P = 0.25 * nbf.mulaff(bv, btop - C.BF[sl])
            ps.append(P)
        polys.append(ps)
    # constant part Q = −(c·m(n) + k + β·y)·N, m(n) = b_top·n
    bt = float(C.BETA)
    Q = -(C.C0F * nbf.mulaff(Nq, btop) + nbf.k * Nq + bt * nbf.mulaff(Nq, (0, 1, 0)))
    # LP variables: a[slot, j, b] (b = 0..5), e[slot, j, b] (b = 1..5), t[m] (m = 1..NM−1)
    S = len(SLOTS); K = KCAND; NB6 = NVAR + 1
    nA = S * K * NB6; nE = S * K * NVAR; nT = NM - 1
    nv = nA + nE + nT
    ia = lambda s, j, b: (s * K + j) * NB6 + b
    ie = lambda s, j, b: nA + (s * K + j) * NVAR + (b - 1)
    it = lambda m: nA + nE + m - 1
    Gc = np.zeros((NM, nA))                        # coefficients of G = Gc @ a + Q
    for s in range(S):
        for j in range(K):
            P = polys[s][j]
            Gc[:, ia(s, j, 0)] = P
            for b in range(1, NB6):
                Gc[:, ia(s, j, b)] = times_s(P, b - 1)
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    def addrow(entries, b):
        nonlocal r
        for c_, v_ in entries:
            rows.append(r); cols.append(c_); vals.append(v_)
        rhs.append(b); r += 1
    for m in range(1, NM):                         # t_m ≥ −G_m; for odd m also t_m ≥ G_m
        nz = np.nonzero(Gc[m])[0]
        if not len(nz) and Q[m] == 0:
            continue
        addrow([(int(c_), -Gc[m, c_]) for c_ in nz] + [(it(m), -1.0)], Q[m])
        if KIND[m] == 2:
            addrow([(int(c_), Gc[m, c_]) for c_ in nz] + [(it(m), -1.0)], -Q[m])
    for s in range(S):
        for j in range(K):
            for b in range(1, NB6):
                addrow([(ia(s, j, b), 1.0), (ie(s, j, b), -1.0)], 0.0)
                addrow([(ia(s, j, b), -1.0), (ie(s, j, b), -1.0)], 0.0)
            addrow([(ia(s, j, 0), -1.0)] + [(ie(s, j, b), 1.0) for b in range(1, NB6)], 0.0)
    A_ub = coo_matrix((vals, (rows, cols)), shape=(r, nv)).tocsr()
    er, ec, ev, eb = [], [], [], []
    q = 0
    for s in range(S):
        for b in range(NB6):
            for j in range(K):
                er.append(q); ec.append(ia(s, j, b)); ev.append(1.0)
            eb.append(1.0 if b == 0 else 0.0); q += 1
    A_eq = coo_matrix((ev, (er, ec)), shape=(q, nv)).tocsr()
    cobj = np.zeros(nv); cobj[:nA] = -Gc[0]; cobj[nA + nE:] = 1.0          # minimize −(G_0 − Σ t)
    bounds = [(None, None)] * nA + [(0, None)] * (nE + nT)
    res = linprog(cobj, A_ub=A_ub, b_ub=np.array(rhs), A_eq=A_eq, b_eq=np.array(eb), bounds=bounds,
                  method="highs", options=LPOPT)
    if res.status != 0:
        return None
    val = -res.fun + Q[0]
    a = res.x[:nA].reshape(S, K, NB6)
    return cands, a, val


def _slack(row):
    return row[0] - sum(abs(x) for x in row[1:])


def round_beta(a):
    """Rounds the floats a[slot] (K×6) to integers (over QA). None if the conditions fail."""
    out = []
    for A in a:
        A = np.array(A, float)
        A[:, 1:] *= (1 - 1e-9)
        I = [[int(x) for x in row] for row in np.rint(A * QA)]
        K = len(I)
        for j in range(K):                       # a vertex without slack gives its linear coefficients to another vertex
            if _slack(I[j]) < 0:
                for b in range(1, NVAR + 1):
                    d = I[j][b]; I[j][b] = 0
                    jj = max(range(K), key=lambda t: _slack(I[t]))
                    I[jj][b] += d
        for b in range(1, NVAR + 1):            # Σ_v a_vb = 0
            sm = sum(I[j][b] for j in range(K))
            if sm:
                jj = max(range(K), key=lambda t: _slack(I[t])); I[jj][b] -= sm
        jj = max(range(K), key=lambda t: I[t][0]); I[jj][0] += QA - sum(I[j][0] for j in range(K))
        if any(_slack(row) < 0 for row in I):
            return None
        out.append(I)
    return out


# ---------- exact test ----------
class NBoxX:
    """Exact data of an n box: per slot and vertex the integer polynomial of its part of G (times den·NDEN), and the constant part."""
    def __init__(self, nlo, nhi, k):
        self.nb = C.NBox(nlo, nhi, k, C.BETA)
        self.Nc, self.Nw = self.nb.Nc, self.nb.Nw
        forms = {}
        for si, sl in enumerate(SLOTS):
            for v in range(C.NV):
                forms[(si, v)] = self.slot_form(sl, v)
        mm = C.lin()
        for i in range(3):
            mm = C.ladd(mm, C.lscale(C.N_LIN[i], C.B[C.BTOP][i]))
        coN = C.lscale(C.ladd(C.lscale(mm, self.nb.c), C.lin(c=self.nb.kN, y=self.nb.beta)), -1)
        self.den = C.common_den([f for co in forms.values() for row in co for f in row] + [coN])
        self.forms = forms
        self.coN = C.lin_poly(coN, self.Nc, self.Nw, self.den)
        self.cache = {}

    @staticmethod
    def slot_form(sl, v):
        vv = C.VERTS[v]
        co = [[C.lin() for _ in range(3)] for _ in range(3)]
        if sl is None:
            for i in range(3):
                for j in range(3):
                    co[i][j] = C.lscale(C.N_LIN[i], vv[j])
        else:
            wf = C.lin()
            for i in range(3):
                wf = C.ladd(wf, C.lscale(C.N_LIN[i], C.B[C.BTOP][i] - C.B[sl][i]))
            for i in range(3):
                for j in range(3):
                    co[i][j] = C.lscale(wf, C.B[sl][i] * vv[j] / 4)
        return co

    def part(self, si, v, rp):
        key = (si, v)
        if key not in self.cache:
            co = self.forms[key]
            self.cache[key] = [(i, j, C.lin_poly(co[i][j], self.Nc, self.Nw, self.den)) for i in range(3) for j in range(3)
                               if not all(q == 0 for q in co[i][j])]
        Rq, N = rp
        G = [C.ZERO5] * C.NB
        for i, j, ps in self.cache[key]:
            for m in range(C.NB):
                if not ps[m].is_zero():
                    G[m] = G[m] + ps[m] * Rq[i][j]
        return G


def mix_lb(nbx, rp, cands, I):
    """Lower bound of the mixed G·N·QA·scale (integer, scale = 2^SQ_K·den·NDEN·DEN² > 0)."""
    gens = CTX5.gens()
    Rq, N = rp
    G = [p * QA * N for p in nbx.coN]
    for si in range(len(SLOTS)):
        for j, v in enumerate(cands[si]):
            a = I[si][j]
            if all(x == 0 for x in a):
                continue
            beta = CTX5.from_dict({(0, 0, 0, 0, 0): a[0]})
            for b in range(1, NVAR + 1):
                if a[b]:
                    beta = beta + a[b] * gens[b - 1]
            P = nbx.part(si, v, rp)
            for m in range(C.NB):
                if not P[m].is_zero():
                    G[m] = G[m] + beta * P[m]
    return C.lower_bound(G)


# ---------- the R tree ----------
def rtree(nlo, nhi, k, allowL, use_float, wmin_exp=14, budget=200000):
    DF.init()
    nbx = None if use_float else NBoxX(nlo, nhi, k)
    nb = nbx.nb if nbx else C.NBox(nlo, nhi, k, C.BETA)
    nbf = NBoxF(nlo, nhi, k)
    leaves = []; ev = 0; st = dict(fix=0, mix=0, lpfail=0, lpneg=0, roundfail=0, exactfail=0)
    wmin = DEN >> wmin_exp
    cur = [(ch, [-DEN] * 3, [DEN] * 3) for ch in range(4)]
    while cur:
        nxt = []
        for ch, lo, hi in cur:
            if allowL and C.r_inside_L(ch, lo, hi):
                leaves.append([ch, lo, hi, "L"]); continue
            ev += 1
            if ev > budget:
                return None, ev, st
            cen = [(l + h) / 2 / DEN for l, h in zip(lo, hi)]
            Rf = C.rot_f(C.q_of(ch, cen))
            m = DF.discard(ch, lo, hi, Rf)
            if m is not None:
                leaves.append([ch, lo, hi, "D", m]); continue
            rp = DF.rpolys(ch, lo, hi)
            v0, vf = DF.choose_vertices(nbf.nf, Rf)
            if C.box_lb(nb, rp, v0, vf) >= 0:
                leaves.append([ch, lo, hi, "A", v0, vf]); st["fix"] += 1; continue
            r = float_lp(nbf, ch, lo, hi, Rf)
            if r is None:
                st["lpfail"] += 1
            elif r[2] <= 0:
                st["lpneg"] += 1
            else:
                cands, a, val = r
                if use_float:
                    if val > 1e-9:
                        leaves.append([ch, lo, hi, "M", cands, None]); st["mix"] += 1; continue
                else:
                    I = round_beta(a)
                    if I is None:
                        st["roundfail"] += 1
                    elif mix_lb(nbx, rp, cands, I) >= 0:
                        leaves.append([ch, lo, hi, "M", cands, I]); st["mix"] += 1; continue
                    else:
                        st["exactfail"] += 1
            if max(h - l for l, h in zip(lo, hi)) <= wmin:
                return None, ev, st
            for a_, b_ in DF.split3(lo, hi):
                nxt.append((ch, a_, b_))
        cur = nxt
    return leaves, ev, st


def load_record(tree=None):
    # tree: name of the far record whose n boxes are used (default d28_<prob>_far; d28_<prob>_far_w4 for the tree of width 1/4)
    name = f"{tree or f'd28_{C.PROB}_far'}.boxes.jsonl.gz"
    recs = []
    with gzip.open(name, "rt", encoding="utf-8") as f:
        for s in f:
            r = json.loads(s)
            if r["kind"] == "ok":
                cnt = {}
                for lf in r["leaves"]:
                    cnt[lf[3]] = cnt.get(lf[3], 0) + 1
                recs.append(dict(lo=r["lo"], hi=r["hi"], k=r["k"], old=cnt))
    return recs


def task(args):
    rec, use_float = args
    t0 = time.time()
    k = Fr(rec["k"][0], rec["k"][1])
    inL = C.n_inside_L(rec["lo"], rec["hi"])
    leaves, ev, st = rtree(rec["lo"], rec["hi"], k, inL, use_float)
    cnt = {}
    if leaves is not None:
        for lf in leaves:
            cnt[lf[3]] = cnt.get(lf[3], 0) + 1
    return dict(lo=rec["lo"], hi=rec["hi"], k=rec["k"], old=rec["old"], new=cnt, ok=leaves is not None, ev=ev, st=st,
                sec=round(time.time() - t0, 1), leaves=leaves)


def run(name, sample, procs, use_float, tree=None):
    recs = load_record(tree)
    if sample:
        rng = np.random.default_rng(1)
        idx = sorted(rng.choice(len(recs), size=min(sample, len(recs)), replace=False))
        recs = [recs[i] for i in idx]
    t0 = time.time()
    out = gzip.open(f"{name}.boxes.jsonl.gz", "wt", encoding="utf-8")
    out.write(json.dumps(dict(kind="root", prob=C.PROB, QA=QA, KCAND=KCAND, float=use_float)) + "\n")
    tot = dict(old=0, new=0, ev=0, fail=0, oldA=0, oldD=0, newA=0, newM=0, newD=0)
    rows = []
    if procs > 1:
        from multiprocessing import Pool
        pool = Pool(procs); it = pool.imap(task, [(r, use_float) for r in recs])
    else:
        it = (task((r, use_float)) for r in recs)
    for i, r in enumerate(it):
        out.write(json.dumps(dict(kind="ok" if r["ok"] else "fail", lo=r["lo"], hi=r["hi"], k=r["k"], leaves=r["leaves"])) + "\n")
        out.flush()
        o = sum(r["old"].values()); nn = sum(r["new"].values())
        tot["old"] += o; tot["new"] += nn; tot["ev"] += r["ev"]; tot["fail"] += (not r["ok"])
        tot["oldA"] += r["old"].get("A", 0); tot["oldD"] += r["old"].get("D", 0)
        tot["newA"] += r["new"].get("A", 0); tot["newM"] += r["new"].get("M", 0); tot["newD"] += r["new"].get("D", 0)
        rows.append({k_: v for k_, v in r.items() if k_ != "leaves"})
        print(f"[{i+1}/{len(recs)}] n {[v/NDEN for v in r['lo']]}-{[v/NDEN for v in r['hi']]}: before {o} ({r['old']}) -> new {nn} ({r['new']}), "
              f"evaluated {r['ev']}, {r['st']}, {r['sec']} s ({time.time()-t0:.0f} s)", flush=True)
    out.close()
    tot["seconds"] = round(time.time() - t0, 1)
    json.dump(dict(prob=C.PROB, tree=tree, sample=sample, float=use_float, QA=QA, KCAND=KCAND, total=tot, rows=rows),
              open(f"{name}.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(f"== {name}: n boxes {len(recs)}, leaves before {tot['old']} -> new {tot['new']} (ratio {tot['new']/max(1,tot['old']):.3f}), "
          f"n boxes whose tree did not close {tot['fail']}, {tot}", flush=True)


def replay(name):
    """Check from the record alone (no LP, no floating point): for each n box the cover by the R tree and the test of every leaf (A, M, D, L)."""
    DF.init()
    t0 = time.time()
    with gzip.open(f"{name}.boxes.jsonl.gz", "rt", encoding="utf-8") as f:
        lines = [json.loads(s) for s in f]
    need(lines[0]["kind"] == "root" and lines[0]["prob"] == C.PROB and not lines[0]["float"], "record header")
    need(lines[0]["QA"] == QA, "QA")
    n = dict(A=0, M=0, D=0, L=0, bad=0, nbox=0)
    for r in lines[1:]:
        need(r["kind"] == "ok", "an n box whose tree did not close")
        n["nbox"] += 1
        lo, hi = r["lo"], r["hi"]; k = Fr(r["k"][0], r["k"][1])
        inL = C.n_inside_L(lo, hi)
        nbx = NBoxX(lo, hi, k)
        rl = {}
        for lf in r["leaves"]:
            ch, rlo, rhi, kind = lf[0], lf[1], lf[2], lf[3]
            kk = (ch, tuple(rlo), tuple(rhi))
            need(kk not in rl, "the same R box twice"); rl[kk] = 1
            if kind == "A":
                ok = C.box_lb(nbx.nb, C.rbox_polys(ch, rlo, rhi), lf[4], lf[5]) >= 0
            elif kind == "M":
                cands, I = lf[4], lf[5]
                ok = len(cands) == len(SLOTS) == len(I)
                for si in range(len(SLOTS)):
                    A = I[si]
                    ok = ok and len(A) == len(cands[si]) and all(len(a) == NVAR + 1 for a in A)
                    ok = ok and sum(a[0] for a in A) == QA and all(sum(a[b] for a in A) == 0 for b in range(1, NVAR + 1))
                    ok = ok and all(_slack(a) >= 0 for a in A)
                    ok = ok and len(set(cands[si])) == len(cands[si]) and all(0 <= v < C.NV for v in cands[si])
                ok = ok and mix_lb(nbx, C.rbox_polys(ch, rlo, rhi), cands, I) >= 0
            elif kind == "D":
                ok = lf[4] in DF.NONID and C.discard_lb(C.rbox_polys(ch, rlo, rhi), DF.ROT[lf[4]]) > 0
            elif kind == "L":
                ok = inL and k == 0 and C.r_inside_L(ch, rlo, rhi)
            else:
                ok = False
            n[kind] += 1; n["bad"] += (not ok)
        seen = 0
        cur = [(ch, [-DEN] * 3, [DEN] * 3) for ch in range(4)]
        while cur:
            need(len(cur) <= len(rl) - seen, "hole in the cover")
            nxt = []
            for ch, a, b in cur:
                if (ch, tuple(a), tuple(b)) in rl:
                    seen += 1; continue
                need(max(h - l for l, h in zip(a, b)) > 2, "a branch without a leaf")
                nxt.extend((ch, p, q) for p, q in DF.split3(a, b))
            cur = nxt
        need(seen == len(rl), "cover by the R tree")
    print(f"replay {name}: {n}, {time.time()-t0:.0f} s", flush=True)
    need(n["bad"] == 0, "a leaf fails")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd"); ap.add_argument("--prob", default="icointet"); ap.add_argument("--name", default=None)
    ap.add_argument("--sample", type=int, default=None); ap.add_argument("--procs", type=int, default=1)
    ap.add_argument("--float", action="store_true")
    ap.add_argument("--tree", default=None, help="record whose n boxes are used (e.g. d28_icointet_far_w4)")
    a = ap.parse_args()
    name = a.name or f"rd2c_{C.PROB}" + (f"_s{a.sample}" if a.sample else "") + ("_float" if a.float else "")
    if a.cmd == "run":
        run(name, a.sample, a.procs, a.float, a.tree)
    elif a.cmd == "replay":
        replay(name)
