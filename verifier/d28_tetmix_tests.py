"""Two checks for a record of d28_tetmix.py that its `replay` does not make, and injected errors for `replay`.

nboxes: the n boxes and k_N of the mixed record are those of the far record it was made from (d28_<case>_far_w4), so
        the cover of the n domain is the one checked by `d28_far.py replay` on that record.
tests:  small records (one n box) with one error each; `replay` must refuse every one, for the stated reason, and
        must pass the unchanged small record.

usage (next to d28_tetmix.py and the records): python -X utf8 d28_tetmix_tests.py --prob icointet
       [--name d28_icointet_far_w4m] [--tree d28_icointet_far_w4]
"""
import contextlib, copy, gzip, io, json, os, sys

PROB = sys.argv[sys.argv.index("--prob") + 1] if "--prob" in sys.argv else "icointet"
os.environ["D28_PROB"] = PROB
import d28_tetmix as T  # noqa: E402  (changes to its own directory)


def arg(k, d): return sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d


def rd(name):
    with gzip.open(f"{name}.boxes.jsonl.gz", "rt", encoding="utf-8") as f:
        return [json.loads(s) for s in f]


def verdict(recs):
    """"passed", or the message with which replay refuses."""
    name = f"tmp_tetmix_{PROB}"
    with gzip.open(f"{name}.boxes.jsonl.gz", "wt", encoding="utf-8") as f:
        f.writelines(json.dumps(r) + "\n" for r in recs)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            T.replay(name)
        return "passed"
    except T.C.CheckFailed as e:
        return str(e)
    finally:
        os.remove(f"{name}.boxes.jsonl.gz")


def main():
    name = arg("--name", f"d28_{PROB}_far_w4m"); tree = arg("--tree", f"d28_{PROB}_far_w4")
    recs = rd(name); bad = 0
    key = lambda r: (tuple(r["lo"]), tuple(r["hi"]), tuple(r["k"]))
    a = [key(r) for r in recs[1:]]; b = [key(r) for r in rd(tree) if r["kind"] == "ok"]
    same = len(set(a)) == len(a) and sorted(a) == sorted(b)
    print(f"nboxes {name}: {len(a)} n boxes, {'the same as in' if same else 'DIFFERENT from'} {tree}")
    bad += not same
    has = lambda r, k: any(lf[3] == k for lf in r["leaves"])
    small = min((r for r in recs[1:] if has(r, "M") and has(r, "D")), key=lambda r: len(r["leaves"]))
    local = min((r for r in recs[1:] if has(r, "L")), key=lambda r: len(r["leaves"]))
    QA = T.QA

    def case(label, want, edit=None, rec=small):
        nonlocal bad
        rs = [copy.deepcopy(recs[0]), copy.deepcopy(rec)]
        if edit: edit(rs)
        got = verdict(rs); ok = got == want; bad += not ok
        print(f"{label}: {got} {'as expected' if ok else 'UNEXPECTED, wanted ' + want}", flush=True)

    def leaf(rs, k): return next(lf for lf in rs[1]["leaves"] if lf[3] == k)

    def weight_sum(rs): leaf(rs, "M")[5][0][0][0] += 1                       # Σ a_σv0 = QA + 1

    def linear_sum(rs):                                                     # Σ a_σv1 = 1, slack kept
        rows = leaf(rs, "M")[5][0]; j = max(range(len(rows)), key=lambda t: T._slack(rows[t])); rows[j][1] += 1

    def negative(rs):                                                       # sums kept, one weight negative on the box
        rows = leaf(rs, "M")[5][0]; j = min(range(len(rows)), key=lambda t: rows[t][0]); i = (j + 1) % len(rows)
        d = rows[j][0] + QA; rows[j][0] -= d; rows[i][0] += d

    def wrong_vertices(rs):                                                 # all weight of slot n on the lowest vertex
        lf = leaf(rs, "M"); r = rs[1]
        n = T.NBoxF(r["lo"], r["hi"], T.Fr(*r["k"])).nf
        R = T.C.rot_f(T.C.q_of(lf[0], [(l + h) / 2 / T.DEN for l, h in zip(lf[1], lf[2])]))
        low = int((T.C.VF @ R.T @ n).argmin()); m = len(lf[4][0])
        lf[4][0] = [low] + [v for v in range(T.C.NV) if v != low][:m - 1]
        lf[5][0] = [[QA] + [0] * 5] + [[0] * 6 for _ in range(m - 1)]

    def d_identity(rs): leaf(rs, "D")[4] = next(i for i in range(len(T.DF.ROT)) if i not in T.DF.NONID)
    def drop(rs): rs[1]["leaves"].pop()
    def twice(rs): rs[1]["leaves"].append(rs[1]["leaves"][0])
    def as_local(rs): lf = leaf(rs, "M"); lf[3:] = ["L"]
    def shifted_k(rs): rs[1]["k"] = [rs[1]["k"][0] + rs[1]["k"][1], rs[1]["k"][1]]     # k_N + 1
    def float_rec(rs): rs[0]["float"] = True

    T.DF.init()
    case("unchanged", "passed"); case("unchanged (n box with L leaves)", "passed", rec=local)
    for label, e, want in (
            ("weights of a slot sum to QA + 1", weight_sum, "a leaf fails"),
            ("linear coefficients of a slot sum to 1", linear_sum, "a leaf fails"),
            ("a negative weight", negative, "a leaf fails"),
            ("slot n on the lowest vertex", wrong_vertices, "a leaf fails"),
            ("D leaf with the identity rotation", d_identity, "a leaf fails"),
            ("M leaf relabelled L", as_local, "a leaf fails"),
            ("k_N raised by 1", shifted_k, "a leaf fails"),
            ("one leaf removed", drop, None),
            ("one leaf twice", twice, "the same R box twice"),
            ("record made with --float", float_rec, "record header")):
        if want is None:                        # the missing box is seen as a hole, at one of three places of replay
            rs = [copy.deepcopy(recs[0]), copy.deepcopy(small)]; e(rs); got = verdict(rs)
            ok = got in ("hole in the cover", "a branch without a leaf", "cover by the R tree"); bad += not ok
            print(f"{label}: {got} {'as expected' if ok else 'UNEXPECTED'}", flush=True)
        else:
            case(label, want, e)
    print("== all as expected" if not bad else f"== {bad} UNEXPECTED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
