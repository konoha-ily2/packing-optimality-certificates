"""CH1h: reruns the 38 accepted rows of centre_iv_ch1g.tsv with centre_iv_h1h, in which the gaps of the initial grid are closed.
Usage: python -X utf8 h1h_eps.py <part 0|1|2> (the rows are split by index mod 3). Output centre_iv_h1h_<part>.tsv (same columns as before)."""
import os, sys, time
import centre_iv_h1h as c
D = os.path.dirname(os.path.abspath(__file__)); part = int(sys.argv[1])
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(D, 'centre_iv_ch1g.tsv'), encoding='utf8')]
rows = [r for r in rows if r[4] == 'True']
# assigned in order of length (in decreasing number of boxes, alternating between the 3 parts)
rows.sort(key=lambda r: -int(r[5]))
mine = [r for i, r in enumerate(rows) if i % 3 == part]
with open(os.path.join(D, f'centre_iv_h1h_{part}.tsv'), 'a', encoding='utf8') as f:
    for nm, ss, e, s0, ok, nb, sec, why in mine:
        t0 = time.time(); r = c.run(nm, float(s0), 30_000_000)
        line = f"{nm}\t{ss}\t{e}\t{s0}\t{r['ok']}\t{r['nbox']}\t{time.time() - t0:.1f}\t{r.get('why', '')}\tbefore {nb}"
        print(line, flush=True); f.write(line + '\n'); f.flush()
print('== done', flush=True)
