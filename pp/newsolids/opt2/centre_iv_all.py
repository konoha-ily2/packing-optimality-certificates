"""NS5 stage 0: runs centre_iv.run for each case and each eps and writes centre_iv_<part>.tsv.
Usage: python -X utf8 centre_iv_all.py <part 0|1> <eps,...> [maximal number of boxes]"""
import sys, time, os
import centre_iv as c
# s*: floating-point values of centre_probe (cut off after 7 digits). What is checked is s0 = s* - eps, and s0 is exact as a float.
CASES = [('pr6', 2.0), ('pr8', 2.4142135), ('pr5', 2.0), ('pr5l15', 2.4634517), ('pr5l2', 2.4634517),
         ('pr5l3', 3.0), ('pr6l15', 3.0), ('pr6l2', 3.1565965), ('pr6l3', 3.1565965), ('pr8l15', 3.0),
         ('pr8l2', 4.0), ('pr8l3', 4.1213203), ('pr12l3', 6.0), ('pr3', 1.2247449), ('pr3l3', 2.6750939),
         ('ap4', 1.6817928), ('ap5', 1.7013016), ('ap6', 1.9318517), ('ap8', 2.5629154), ('ap12', 3.8306488)]
part = int(sys.argv[1]); eps = [float(e) for e in sys.argv[2].split(',')]
mb = int(sys.argv[3]) if len(sys.argv) > 3 else 30_000_000
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), f'centre_iv_{part}.tsv')
with open(out, 'a', encoding='utf8') as f:
    for i, (nm, ss) in enumerate(CASES):
        if i % 2 != part:
            continue
        for e in eps:
            t0 = time.time()
            r = c.run(nm, ss - e, mb)
            line = f"{nm}\t{ss}\t{e:g}\t{ss - e!r}\t{r['ok']}\t{r['nbox']}\t{time.time() - t0:.1f}\t{r.get('why', '')}"
            print(line, flush=True); f.write(line + '\n'); f.flush()
            if not r['ok']:
                break
print('== done', flush=True)
