"""CH1g: reruns the rest of the checks with eps (the 10 rows accepted earlier) with the current centre_iv and appends them to centre_iv_ch1g.tsv.
s* has the values of CASES in centre_iv_all.py, and the maximal number of boxes is the same, 30 million."""
import os, time
import centre_iv as c
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'centre_iv_ch1g.tsv')
JOBS = [('pr6', 2.0, 0.0001), ('pr6l15', 3.0, 0.001), ('pr6l2', 3.1565965, 0.0001), ('pr6l3', 3.1565965, 0.0001),
        ('pr8l15', 3.0, 0.0001), ('ap4', 1.6817928, 0.0001), ('ap5', 1.7013016, 0.0001),
        ('pr8l2', 4.0, 0.001), ('pr12l3', 6.0, 0.001), ('ap12', 3.8306488, 0.001)]
with open(OUT, 'a', encoding='utf8') as f:
    for nm, ss, e in JOBS:
        t0 = time.time(); r = c.run(nm, ss - e, 30_000_000)
        line = f"{nm}\t{ss}\t{e:g}\t{ss - e!r}\t{r['ok']}\t{r['nbox']}\t{time.time() - t0:.1f}\t{r.get('why', '')}"
        print(line, flush=True); f.write(line + '\n'); f.flush()
print('== done', flush=True)
