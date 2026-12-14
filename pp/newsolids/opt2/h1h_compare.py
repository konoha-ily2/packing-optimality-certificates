"""CH1h: compares the results of the rerun with the earlier ones (the tsv with eps and the jsonl of the far region)."""
import json, glob
old = {}
for l in open('centre_iv_ch1g.tsv', encoding='utf8'):
    r = l.rstrip('\n').split('\t'); old[(r[0], r[2])] = r
new = {}
for f in sorted(glob.glob('centre_iv_h1h_*.tsv')):
    for l in open(f, encoding='utf8'):
        r = l.rstrip('\n').split('\t'); new[(r[0], r[2])] = r
diff = [k for k in new if new[k][3] != old[k][3] or new[k][4] != old[k][4]]
same_n = sum(new[k][5] == old[k][5] for k in new)
rel = [int(new[k][5]) / int(old[k][5]) for k in new]
print('eps rows', len(new), 'accepted', sum(r[4] == 'True' for r in new.values()), 'total boxes', sum(int(r[5]) for r in new.values()),
      'total seconds', round(sum(float(r[6]) for r in new.values()), 1), 'different from before (s0, accepted)', diff, 'same number of boxes', same_n, 'range of the ratio', (round(min(rel),4), round(max(rel),4)))
o = {}
for l in open('outer_runs_ch1g.jsonl', encoding='utf8'):
    d = json.loads(l); o[d['key']] = d
n = [json.loads(l) for l in open('outer_runs_h1h.jsonl', encoding='utf8')]
print('outer cases', len(n), 'accepted', sum(d['ok'] for d in n), 'seconds', round(sum(d['sec'] for d in n), 1))
for d in n:
    p = o.get(d['key']); same = p and all(p.get(k) == d.get(k) for k in ('ok', 'nbox', 'nexcl', 's0'))
    print(d['key'], d['ok'], d['nbox'], d['nexcl'], d['sec'], 'same as before' if same else ('before:', p and (p['nbox'], p['nexcl'])))
