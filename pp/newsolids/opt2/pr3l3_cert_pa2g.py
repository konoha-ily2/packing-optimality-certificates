"""PA2g (12/08, written by Claude (Opus 5.5), before review): the far region of pr3l3 with the gaps of the initial 8^3 grid closed.

pr3l3_cert_ns5g.py and pr3l3_runs_ns5g.jsonl are not changed. This script reads the source of pr3l3_cert_ns5g.cmd_outer, replaces
the one line for the upper ends of the grid
    hi = lo + (gg[1] - gg[0])
by
    hi = np.array([[gg[a + 1], gg[b + 1], gg[c + 1]] for a in range(m) for b in range(m) for c in range(m)])
(the same form as in outer_iv_ns5f.py: the same float as lo of the neighbouring box) and runs it. The other lines are those of ns5g
(an assert checks that the line to be replaced occurs exactly once). The pkl is only read.

Subcommands
  grid       : checks that the corrected grid has no gaps (the ends of neighbouring boxes are the same value, the outer ends are ±width0), and prints the number of gaps of the earlier form.
  outer rho0 [maximal number of boxes] : runs the far region on the corrected grid (called as before).
The results are appended to pr3l3_runs_pa2g.jsonl, one line each."""
import sys, os, json, time, inspect
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pr3l3_cert_ns5g as G

OUT = os.path.join(HERE, 'pr3l3_runs_pa2g.jsonl')
OLD = "hi = lo + (gg[1] - gg[0])"
NEW = "hi = np.array([[gg[a + 1], gg[b + 1], gg[c + 1]] for a in range(m) for b in range(m) for c in range(m)])   # PA2g"
M, WIDTH0 = 8, 0.41422        # the defaults of m and width0 in cmd_outer (grid checks that they are the same values)


def patched_outer():
    src = inspect.getsource(G.cmd_outer)
    assert src.count(OLD) == 1, src.count(OLD)
    assert 'm = 8\n' in src and 'width0=0.41422' in src and 'gg = np.linspace(-width0, width0, m + 1)' in src
    ns = {}
    exec(compile(src.replace(OLD, NEW), 'pr3l3_cert_ns5g.cmd_outer[PA2g]', 'exec'), G.__dict__, ns)
    return ns['cmd_outer']


def grids(m=M, width0=WIDTH0):
    gg = np.linspace(-width0, width0, m + 1)
    lo = np.array([[gg[a], gg[b], gg[c]] for a in range(m) for b in range(m) for c in range(m)])
    hi_old = lo + (gg[1] - gg[0])
    hi_new = np.array([[gg[a + 1], gg[b + 1], gg[c + 1]] for a in range(m) for b in range(m) for c in range(m)])
    return gg, lo, hi_old, hi_new


def gaps(gg, lo, hi, m=M):
    """For each axis, counts where the upper end of box i (0..m-2) is smaller than the lower end of box i+1 (gap) and where it is larger (overlap).
    The boxes are in lexicographic order of (a, b, c), so the index along axis j is idx[:, j]."""
    idx = np.array([[a, b, c] for a in range(m) for b in range(m) for c in range(m)])
    rep = []
    for j in range(3):
        gap, over = set(), set()
        for i in range(m - 1):
            up = hi[idx[:, j] == i, j]; dn = lo[idx[:, j] == i + 1, j]
            assert len(set(dn.tolist())) == 1
            d = dn[0]
            if (up < d).any(): gap.add(i)
            if (up > d).any(): over.add(i)
        rep.append(dict(axis=j, gap=sorted(gap), overlap=sorted(over)))
    return rep


def cmd_grid():
    gg, lo, hi_old, hi_new = grids()
    m = M
    idx = np.array([[a, b, c] for a in range(m) for b in range(m) for c in range(m)])
    # corrected grid: every box is [gg[i], gg[i+1]] along each axis (elements of the same array gg, equal bit for bit)
    assert lo.shape == hi_new.shape == (m ** 3, 3)
    for j in range(3):
        assert (lo[:, j].view(np.int64) == gg[idx[:, j]].view(np.int64)).all()
        assert (hi_new[:, j].view(np.int64) == gg[idx[:, j] + 1].view(np.int64)).all()
    assert (np.diff(gg) > 0).all()
    # outer ends: the two ends of linspace are -width0 and width0 themselves
    assert gg[0] == -WIDTH0 and gg[-1] == WIDTH0
    assert lo.min(0).tolist() == [-WIDTH0] * 3 and hi_new.max(0).tolist() == [WIDTH0] * 3
    # each of the 8^3 triples (a, b, c) occurs once
    assert len({tuple(r) for r in idx.tolist()}) == m ** 3
    new = gaps(gg, lo, hi_new); old = gaps(gg, lo, hi_old)
    assert all(not r['gap'] and not r['overlap'] for r in new), new
    # earlier form: (lower end of the neighbouring box - upper end of the box) in ulp. Positive = gap, negative = overlap, 0 = the same value
    ulps = []
    for i in range(m - 1):
        u = float(hi_old[idx[:, 0] == i, 0][0]); d = float(gg[i + 1])
        ulps.append(float((d - u) / np.spacing(abs(d))) if d != 0 else float(d - u))
    old_top = float(hi_old.max(0).min())
    return dict(step='grid', when=time.strftime('%Y-%m-%d %H:%M'), m=m, width0=WIDTH0, nbox0=m ** 3,
                new=new, new_ok=True, old=old, old_lo_next_minus_hi_ulps_axis0=ulps,
                old_top=old_top, old_top_covers_width0=bool(old_top >= WIDTH0))


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'grid': r = cmd_grid()
    elif cmd == 'outer':
        patched_outer()                      # run the assert of the replacement first
        g = cmd_grid(); assert g['new_ok']
        r = patched_outer()(float(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 30_000_000)
        r['grid'] = 'PA2g'
    else: raise SystemExit(cmd)
    line = json.dumps(r, ensure_ascii=False, default=str)
    print(line, flush=True)
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line + '\n')
