"""A9q (2026-11-29): write the local part of way X (pp/global_opt/d45x_dodintet_local.py, leaves in
d45x_dodintet_local.leaves.jsonl.gz) into PackLean/A9q/LocalXData.lean, in the form of PackLean/A9q/LocalXCore.lean.

--wide: use the record with the tubes widened by 2^−20 (pp/global_opt/a9q_local_wide.{json,leaves.jsonl.gz},
  a run of d45x_dodintet_local.py with D45_TUBES set to the widened tubes). The far L leaves are decided with the
  rational tubes of way Y, so the local part is shown on wider K tubes that contain them. This is the input of the
  stored LocalXData.lean.
--probe: also write PackLean/A9q/LocalXProbe/{Split,F<tube><face>}.lean for measurements (candidate split only,
  one face per file, decide +kernel).
Checks done here: the tube constants equal the Tube of d45x, the leaf trees are exhausted by the Python split,
and the numbers of leaves.
  python -X utf8 lean/tools/a9q/export_local_x.py --wide"""
import os, sys, json, gzip, math, argparse
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.normpath(os.path.join(HERE, "..", ".."))
GO = os.path.normpath(os.path.join(LEAN, "..", "pp", "global_opt"))
sys.path.insert(0, GO); sys.path.insert(0, HERE)
WIDE = "--wide" in sys.argv
# the widened tubes (by 2^−20): override of d45_dodintet_common.TUBES, set before the import
WIDE_TUBES = ('{"T_A": ["A", ["-262145/2097152","262145/2097152"], "65537/2097152", "1"], '
              '"T_B": ["B", ["-917505/2097152","262145/2097152"], "65537/2097152", "1"]}')
if WIDE:
    os.environ["D45_TUBES"] = WIDE_TUBES
elif "D45_TUBES" in os.environ:
    raise SystemExit("NG: D45_TUBES is set (use --wide)")
import ktower as KT                 # noqa: E402
import d45x_dodintet_common as C    # noqa: E402
import d45x_dodintet_local as LM    # noqa: E402

SQK = 120
ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"


def need(c, msg):
    if not c:
        raise SystemExit("NG: " + msg)


def T8(x, scale):
    v = [f * scale for f in KT.flat(KT.toT(x))]
    need(all(f.denominator == 1 for f in v), f"not integral after scaling by {scale}")
    return [int(f) for f in v]


def den8(xs):
    D = 1
    for x in xs:
        for f in KT.flat(KT.toT(x)):
            D = math.lcm(D, f.denominator)
    return D


def fe(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def ilist(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def r2(x):
    x = Fr(x); return f"({x.numerator}, {x.denominator})"


ap = argparse.ArgumentParser(); ap.add_argument("--probe", action="store_true"); ap.add_argument("--wide", action="store_true")
args = ap.parse_args()

# vertices
VK = C.VK
DV = den8([x for v in VK for x in v])
VERTS = [[T8(x, DV) for x in v] for v in VK]

# brackets of the basis
B = KT.basis_mp(80)
import mpmath as mp  # noqa: E402
SQB = []
for i, b in enumerate(B):
    lo = int(mp.floor(b * 2 ** SQK))
    SQB.append((lo, lo) if i == 0 else (lo, lo + 1))
need(SQB[0] == (2 ** SQK, 2 ** SQK), "basis 1")

# tubes
TUBE = {}
for nm, side in (("T_A", 0), ("T_B", 1)):
    sp = C.tube_spec(nm)
    need(sp["ws"] == 1, "ws = 1")
    need({"A": 0, "B": 1}[sp["side"]] == side, "side")
    _, qc = C.tube_center(sp["side"])
    dq = den8(qc)
    dl = den8(list(sp["P0"]) + list(sp["d"]))
    for x in sp["w"]:
        dl = math.lcm(dl, Fr(x).denominator)
    TUBE[nm] = dict(side=side, ulo=Fr(sp["ulo"]), uhi=Fr(sp["uhi"]), r0=Fr(sp["r0"]), dl=dl,
                    p0=[T8(x, dl) for x in sp["P0"]], d=[T8(x, dl) for x in sp["d"]],
                    w=[int(Fr(x) * dl) for x in sp["w"]], q=[T8(x, dq) for x in qc], dq=dq)
    print(f"{nm}: dl = {dl} ({dl.bit_length()} bits), dq = {dq}", flush=True)


def read_gz(fn):
    with gzip.open(os.path.join(GO, fn), "rt", encoding="utf-8") as f:
        return [json.loads(s) for s in f]


lines = read_gz("a9q_local_wide.leaves.jsonl.gz" if WIDE else "d45x_dodintet_local.leaves.jsonl.gz")
hd = lines[0]
need(hd == json.loads(json.dumps(LM.header(["T_A", "T_B"]))), "local header differs from d45x_dodintet_common now")
LOC = {}
for nm in ("T_A", "T_B"):
    tb = LM.Tube(nm)
    idx = {json.dumps(LM.cand_key(c)): i for i, c in enumerate(tb.cands)}
    cands = [[c["top"]] + [c["vs"][f] for f in (0, 1, 3)] for c in tb.cands]
    need(all(c["vs"][2] is None for c in tb.cands), "face 2 has no vertex")
    lv = {}; den = 1
    for r in lines[1:]:
        if r["c"] != nm:
            continue
        k = (tuple(r["lo"]), tuple(r["hi"]))
        need(k not in lv, "duplicate leaf")
        i = idx.get(json.dumps(r["cand"]))
        need(i is not None, "candidate not in the table")
        lv[k] = i
        for s_ in r["lo"] + r["hi"]:
            den = max(den, Fr(s_).denominator)
    D = 2 * den
    need(D & (D - 1) == 0, "dyadic")
    faces = []
    for name, lo, hi in LM.root_leaves(tb):
        toks = []; cnt = 0
        stack = [(lo, hi)]
        while stack:
            l, h = stack.pop()
            k = (tuple(str(x) for x in l), tuple(str(x) for x in h))
            if k in lv:
                toks.append("a" + ALPH[lv[k]]); cnt += 1
            else:
                toks.append(".")
                need(len(toks) < 10 ** 6, "local tree is not exhausted")
                (l1, h1), (l2, h2) = LM.split(tb, l, h)
                stack.append((l2, h2)); stack.append((l1, h1))
        faces.append(dict(name=name, toks="".join(toks), n=cnt))
    need(sum(f["n"] for f in faces) == len(lv), f"local cover {nm}")
    need(len(cands) <= 62, "candidates fit the alphabet")
    LOC[nm] = dict(cands=cands, D=D, faces=faces, n=len(lv))
    print(f"local {nm}: candidates {len(cands)}, leaves {len(lv)} (faces {[f['n'] for f in faces]}), D = 2^{D.bit_length() - 1}",
          flush=True)
need(LOC["T_A"]["n"] == 2670 and LOC["T_B"]["n"] == 1002, "local leaf counts (NOTES 10.2)")


def tube_s(t):
    return (f"{{ side := {t['side']}, ulo := {r2(t['ulo'])}, uhi := {r2(t['uhi'])}, r0 := {r2(t['r0'])}, dl := {t['dl']},\n"
            f"    p0 := [{', '.join(fe(x) for x in t['p0'])}],\n    d := [{', '.join(fe(x) for x in t['d'])}],\n"
            f"    w := {ilist(t['w'])},\n    q := [{', '.join(fe(x) for x in t['q'])}] }}")


HEAD = "-- Generated by lean/tools/a9q/export_local_x.py (A9q). Do not edit.\n"
NS = "PackLean.A9q.LocalX"
s = HEAD + "import PackLean.A9q.LocalXCore\n\nnamespace " + NS + "\n\n"
s += f"def tubeA : TubeX :=\n  {tube_s(TUBE['T_A'])}\n\n"
s += f"def tubeB : TubeX :=\n  {tube_s(TUBE['T_B'])}\n\n"
s += "/-- the data of the local lemma of way X (pp/global_opt/d45x_dodintet_local.py) -/\n"
s += "def PL : PrmX where\n"
s += f"  dv := {DV}\n"
s += "  verts := [\n    " + ",\n    ".join("[" + ", ".join(fe(x) for x in v) + "]" for v in VERTS) + "]\n"
s += "  sqb := [" + ", ".join(f"({a}, {b})" for a, b in SQB) + "]\n"
s += f"  sqk := {SQK}\n"
s += "  tA := tubeA\n  tB := tubeB\n\n"
for nm, s_ in (("T_A", "A"), ("T_B", "B")):
    L = LOC[nm]
    s += f"def cands{s_} : List (List Nat) := [{', '.join(ilist(c) for c in L['cands'])}]\n\n"
    s += f"def D{s_} : Int := {L['D']}\n\n"
    s += f"/-- the leaves of {nm}, one preorder string per root face (faces ζ̂_ax = ±1 in the Python order) -/\n"
    for fi, f in enumerate(L["faces"]):
        tk = f["toks"]; parts = [tk[i:i + 1000] for i in range(0, len(tk), 1000)] or [""]
        for j, pt in enumerate(parts):
            s += f"def tok{s_}{fi}_{j} : List Char := [" + ", ".join(f"'{ch}'" for ch in pt) + "]\n\n"
        s += f"def tok{s_}{fi} : List Char := " + " ++ ".join(f"tok{s_}{fi}_{j}" for j in range(len(parts))) + "\n\n"
    s += f"def faces{s_} : List (List Char) := [{', '.join(f'tok{s_}{fi}' for fi in range(8))}]\n\n"
    s += f"/-- leaves per face -/\ndef nleaves{s_} : List Nat := {ilist([f['n'] for f in L['faces']])}\n\n"
s += "end " + NS + "\n"
out = os.path.join(LEAN, "PackLean", "A9q", "LocalXData.lean")
open(out, "w", encoding="utf-8", newline="\n").write(s)
print(out, os.path.getsize(out), "bytes", flush=True)

if args.probe:
    pd = os.path.join(LEAN, "PackLean", "A9q", "LocalXProbe"); os.makedirs(pd, exist_ok=True)
    pre = (HEAD + "import PackLean.A9q.LocalXData\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
           "namespace " + NS + "\n\n")
    open(os.path.join(pd, "Split.lean"), "w", encoding="utf-8", newline="\n").write(
        pre + "theorem split_okB : (tubeCands PL PL.tB candsB).isSome = true := by decide +kernel\n\nend " + NS + "\n")
    for s_, nm in (("A", "T_A"), ("B", "T_B")):
        for fi in range(8):
            body = (f"theorem face{s_}{fi}_ok : (match tubeCands PL PL.t{s_} cands{s_} with\n"
                    f"    | some cs => faceRunX PL PL.t{s_} cs D{s_} {fi} tok{s_}{fi}\n"
                    f"    | none => (false, 0)) = (true, {LOC[nm]['faces'][fi]['n']}) := by decide +kernel\n")
            open(os.path.join(pd, f"F{s_}{fi}.lean"), "w", encoding="utf-8", newline="\n").write(pre + body + "\nend " + NS + "\n")
    print("probe files in", pd)
