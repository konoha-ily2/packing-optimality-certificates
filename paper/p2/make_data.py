"""Makes the data tables of p2.tex from the result files and compares the numbers of the manuscript with the exact values (PA2d, 12/07).

Usage (from the root of the repository; needs sympy; about 1 minute):
  python -X utf8 paper/p2/make_data.py           writes gen_box.tex, gen_poly.tex, gen_conf.tex, gen_trees.tex and prints the comparisons
  python -X utf8 paper/p2/make_data.py --check   comparisons only, nothing is written (also checks that the present gen_*.tex are the same)
Exit code: 0 = everything agrees, 1 = something does not agree.

Files written (read by \\input in the appendix app:data of p2.tex; not edited by hand):
  gen_box.tex   rows of the table tab:data (1 row per case, 18 cases). Neighbourhood: among the accepted rows of local_runs_{a,b,c,d}.jsonl
                the one with the same (rho0, zw) as outer_runs_ns5f.jsonl; for pr3l3, pr3l3_runs_ns5g.jsonl
                (neighbourhood) and pr3l3_runs_pa2g.jsonl (far region, the rerun with the gaps of the grid closed, PA2g 12/08)
  gen_poly.tex  P_16 in full, and the table of the minimal polynomials of the other values (computed with sympy from the closed forms)
  gen_conf.tex  3 tables of the upper-bound configurations (PA2x 12/08): k and the corner sigma for 17 cases (exact_upper_*.jsonl), f1, y^, s^ of pr3l3 and
                the interval of z (NS5L/Pr3Root.lean in Lean), the pentagons of pr5l3 n=3 (plateau_upper.jsonl)
  gen_trees.tex numbers of leaves of each tree in Lean (rows of the table tab:trees; counts the tokens in NS5L/<case>Side, Cap and so on)
What is compared:
  1. the coefficients of P_16 agree in 5 places: p3l3Poly in Lean (NS5L/SpecPr3.lean), Ql in Lean (A12/Test/RootPr3.lean),
     the README of opt2, POLY16 in pr3l3_cert_ns5g.py, s_poly in pr3l3_runs.jsonl
  2. 3 facts with sympy: P_16 is irreducible over Q, has exactly 1 real root in [2.67509, 2.67510], and no real root above 2.67510
  3. the minimal polynomials of the closed forms are those (minpoly) of exact_upper_*.jsonl, and the values agree to 18 digits
  4. table tab:results of p2.tex: the expressions of the values (the same strings as in the table of the appendix), the decimals (exact values rounded to 7 digits) and the column "K=-K" (column 2 of n02_flags.tsv)
  5. s in n02_flags.tsv (the side of the recorded configuration) is larger than s* by 0 to 4e-7
"""
import json
import os
import re
import sys

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
OPT2 = os.path.join(ROOT, 'pp', 'newsolids', 'opt2')
X = sp.Symbol('X')
s = sp.Symbol('s')
sq = sp.sqrt

POLY16 = (36922775409, 0, -1469419328832, 0, 24279313097620, 0, -216509009778208, 0, 1134014707688278, 0,
          -3540332536407936, 0, 6309122517499572, 0, -5684741710289568, 0, 1853020188851841)
LO, HI = sp.Rational(267509, 100000), sp.Rational(267510, 100000)

V_PR5 = (sq(650 + 290 * sq(5)) - 15 - 5 * sq(5)) / 4
V_PR6 = (sq(2) + 2 * sq(6)) / 2
# case (in the order of the table) -> exact value. pr3l3 is None (the largest real root of P_16)
VALUES = [
    ('pr3', sq(6) / 2), ('pr3l3', None), ('pr5', sp.Integer(2)), ('pr5l15', V_PR5), ('pr5l2', V_PR5),
    ('pr5l3', sp.Integer(3)), ('pr6l15', sp.Integer(3)), ('pr6l2', V_PR6), ('pr6l3', V_PR6),
    ('pr8l15', sp.Integer(3)), ('pr8l2', sp.Integer(4)), ('pr8l3', (4 + 3 * sq(2)) / 2),
    ('pr12l3', sp.Integer(6)), ('ap4', sp.Integer(2) ** sp.Rational(3, 4)), ('ap5', sq((10 + 2 * sq(5)) / 5)),
    ('ap6', 2 * sp.cos(sp.pi / 12)), ('ap8', sp.cos(sp.pi / 16) / sp.sin(sp.pi / 8)),
    ('ap12', sp.cos(sp.pi / 24) / sp.sin(sp.pi / 12)),
]
# expressions of the values in the table of the appendix (LaTeX). Cases with the same value are grouped
VALUE_TEX = [
    (['pr3'], r'\sqrt6/2'),
    (['pr5l15', 'pr5l2'], r'\tfrac14(\sqrt{650+290\sqrt5}-15-5\sqrt5)'),
    (['pr6l2', 'pr6l3'], r'\tfrac12(\sqrt2+2\sqrt6)'),
    (['pr8l3'], r'\tfrac12(4+3\sqrt2)'),
    (['ap4'], r'2^{3/4}'),
    (['ap5'], r'\sqrt{(10+2\sqrt5)/5}'),
    (['ap6'], r'2\cos(\pi/12)'),
    (['ap8'], r'\cos(\pi/16)/\sin(\pi/8)'),
    (['ap12'], r'\cos(\pi/24)/\sin(\pi/12)'),
]
KIND_TEX = {'point': 'point', 'tube': 'tube', 'wtube': 'width tube', 'ltube': 'left tube'}

bad = []


def say(ok, text):
    print(('agrees: ' if ok else 'DOES NOT AGREE: ') + text)
    if not ok:
        bad.append(text)


def jl(name):
    with open(os.path.join(OPT2, name), encoding='utf-8') as f:
        return [json.loads(ln) for ln in f if ln.strip()]


def read(*parts):
    with open(os.path.join(ROOT, *parts), encoding='utf-8') as f:
        return f.read()


def num(n):
    """1234567 → 1{,}234{,}567"""
    return f'{n:,}'.replace(',', '{,}')


def dec(x):
    return ('%g' % x)


# ---------- 1. coefficients of P_16 ----------
def coeffs_from_expr(text, var):
    e = sp.sympify(text.replace('^', '**'), locals={var: s})
    return tuple(sp.Poly(e, s).all_coeffs())


def check_poly_sources():
    lean = read('lean', 'PackLean', 'NS5L', 'SpecPr3.lean')
    m = re.search(r'def p3l3Poly \(s : ℝ\) : ℝ :=\s*(.*?)\n\s*\n', lean, re.S)
    say(m is not None and coeffs_from_expr(' '.join(m.group(1).split()), 's') == POLY16,
        'P_16: p3l3Poly in Lean (NS5L/SpecPr3.lean)')
    has_ql = os.path.exists(os.path.join(ROOT, 'lean', 'PackLean', 'A12', 'Test', 'RootPr3.lean'))
    ql = read('lean', 'PackLean', 'A12', 'Test', 'RootPr3.lean') if has_ql else ''
    m = re.search(r'def Ql : UP := \[(.*?)\]', ql)
    if not has_ql:
        print('skipped: Ql (A12/Test/RootPr3.lean is not in this repository; no theorem of the paper uses it)')
    else:
        say(m is not None and tuple(int(t) for t in m.group(1).split(','))[::-1] == POLY16,
            'P_16: Ql in Lean (A12/Test/RootPr3.lean, lowest degree first)')
    readme = read('pp', 'newsolids', 'opt2', 'README.md')
    m = re.search(r'\*\*(36922775409 s¹⁶.*?) = 0\*\*', readme)
    ok = False
    if m:
        t = m.group(1).replace('−', '-')
        t = re.sub(r's([⁰¹²³⁴⁵⁶⁷⁸⁹]+)', lambda g: '*s**' + g.group(1).translate(str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789')), t)
        ok = coeffs_from_expr(t, 's') == POLY16
    say(ok, 'P_16: the formula in the README of opt2')
    src = read('pp', 'newsolids', 'opt2', 'pr3l3_cert_ns5g.py')
    m = re.search(r'POLY16 = \((.*?)\)', src, re.S)
    say(m is not None and tuple(int(t) for t in m.group(1).split(',')) == POLY16, 'P_16: POLY16 in pr3l3_cert_ns5g.py')
    ex = [r for r in jl('pr3l3_runs.jsonl') if r.get('step') == 'exact'][-1]
    say(coeffs_from_expr(ex['s_poly'], 's') == POLY16, 'P_16: s_poly in pr3l3_runs.jsonl')
    fa = [r for r in jl('pr3l3_runs_ns5g.jsonl') if r.get('step') == 'factors'][-1]
    say(fa['s_poly_is_POLY16'] and fa['s_factors'] == [[16, 1], [16, 0], [32, 0]],
        'P_16: the row factors in pr3l3_runs_ns5g.jsonl (only one factor, of degree 16, has the root)')


# ---------- 2. 3 facts with sympy ----------
def check_poly_facts():
    p = sp.Poly(POLY16, s, domain='ZZ')
    say(p.is_irreducible, 'P_16 is irreducible over Q (sympy)')
    n_in = p.count_roots(LO, HI)
    say(n_in == 1, f'P_16 has {n_in} real root(s) in [2.67509, 2.67510] (Sturm, rational ends)')
    n_all = p.count_roots()
    n_above = p.count_roots(HI, None)
    say(n_above == 0 and n_all == 8, f'P_16 has {n_all} real roots, {n_above} of them above 2.67510 (so the root in the interval is the largest)')
    say(p.eval(LO) < 0 < p.eval(HI), 'P_16(2.67509) < 0 < P_16(2.67510)')
    root = sp.CRootOf(p, n_all - 1)
    return p, root


# ---------- 3. minimal polynomials ----------
def minpolys(root16):
    out = {}
    for key, v in VALUES:
        if v is None:
            out[key] = (root16, None)
        else:
            out[key] = (v, sp.Poly(sp.minimal_polynomial(v, X), X))
    rows = {}
    for name in ('exact_upper_a.jsonl', 'exact_upper_b.jsonl', 'exact_upper_ns5f.jsonl'):
        for r in jl(name):
            rows[r['key']] = r
    for key, (v, mp_) in out.items():
        if mp_ is None:
            continue
        r = rows.get(key)
        if r is None:
            say(False, f'{key}: no row in exact_upper')
            continue
        same = sp.Poly(sp.sympify(r['minpoly']), X) == mp_
        close = abs(sp.N(v, 30) - sp.Float(r['s_star_num'], 30)) < sp.Float('1e-18')
        say(same and close, f'{key}: minimal polynomial {mp_.as_expr()} and value (row of exact_upper)')
    return out


# ---------- 4, 5. table tab:results and n02_flags ----------
def check_results_table(vals):
    flags = {}
    with open(os.path.join(OPT2, 'n02_flags.tsv'), encoding='utf-8') as f:
        for ln in f:
            c = ln.rstrip('\n').split('\t')
            if len(c) >= 6:
                flags[c[0]] = (c[1] == 'True', c[2] == 'True', float(c[5]))
    tex = read('paper', 'p2', 'p2.tex')
    body = tex[tex.index(r'\label{tab:results}'):]
    body = body[:body.index(r'\end{tabular}')]
    rows = re.findall(r'\\case\{(\w+?)incub\\_n0(\d)\}\s*&(.*?)\\\\', body)
    say(len(rows) == 21, f'table tab:results has {len(rows)} rows')
    for key, n, rest in rows:
        col = [c.strip() for c in rest.split('&')]
        sym_tex, val_tex, approx = col[1], col[2], col[3]
        want_tex = [vt for keys, vt in VALUE_TEX if key in keys]
        if want_tex and val_tex not in ('same', 'as $n=2$'):
            say(val_tex == '$' + want_tex[0] + '$', f'{key}_n0{n}: the expression of the value is that of the table in the appendix')
        v = vals[key][0]
        want = sp.N(v, 30)
        if v.is_Integer:
            good = approx == str(v)
        else:
            good = approx == str(sp.Float(want, 30).round(7)).rstrip('0')[:len(approx)] and \
                abs(sp.Float(approx) - want) <= sp.Float('0.5e-7')
        say(good, f'{key}_n0{n}: decimals {approx} (exact value {sp.N(v, 12)})')
        fl = flags.get(f'{key}incub_n02')
        if fl is None:
            say(False, f'{key}: no row in n02_flags.tsv')
            continue
        say((sym_tex == 'yes') == fl[0] and fl[1], f'{key}_n0{n}: K=-K is {sym_tex} (n02_flags has {fl[0]})')
        if n == '2':
            d = fl[2] - float(want)
            say(0 < d < 4e-7, f'{key}: s - s* = {d:.2e} for n02_flags')


# ---------- making the tables ----------
def box_rows():
    outer = {r['key']: r for r in jl('outer_runs_ns5f.jsonl')}
    local = []
    for name in ('local_runs_a.jsonl', 'local_runs_b.jsonl', 'local_runs_c.jsonl', 'local_runs_d.jsonl'):
        local += jl(name)
    g = jl('pr3l3_runs_ns5g.jsonl')
    # PA2g (12/08): the far region of pr3l3 is taken from the rerun with the gaps of the initial grid closed (pr3l3_runs_pa2g.jsonl); the neighbourhood stays ns5g
    outer['pr3l3'] = [r for r in jl('pr3l3_runs_pa2g.jsonl') if r.get('step') == 'outer'][-1]
    outer['pr3l3'].setdefault('zw', None)
    local.append([r for r in g if r.get('step') == 'local'][-1])
    lines = []
    for key, _ in VALUES:
        o = outer[key]
        hit = [r for r in local if r['key'] == key and r['ok'] and r['rho0'] == o['rho0'] and r.get('zw') == o.get('zw')]
        if not (o['ok'] and len(hit) == 1):
            say(False, f'{key}: {len(hit)} accepted rows for the neighbourhood (should be 1)')
            continue
        lo = hit[0]
        kind = lo['kind']
        if kind == 'tube' and lo.get('tool') == 'local_w.py':
            kind = 'wtube'
        zw = '--' if lo.get('zw') is None else dec(lo['zw'])
        lines.append(rf'\case{{{key}}} & {KIND_TEX[kind]} & ${dec(lo["rho0"])}$ & {zw if zw == "--" else "$" + zw + "$"} & '
                     rf'${num(lo["nbox"])}$ & ${num(o["nbox"])}$ & ${num(o["nexcl"])}$\\')
    say(len(lines) == 18, f'table tab:data has {len(lines)} rows')
    # \bottomrule goes here (it cannot come right after \input in a table)
    return ('% made by make_data.py from pp/newsolids/opt2/*.jsonl; do not edit\n' + '\n'.join(lines)
            + '\\bottomrule\n')


def poly_tex(p, var, per_line=None):
    terms = []
    for (e,), c in p.terms():
        mon = '' if e == 0 else (var if e == 1 else f'{var}^{{{e}}}')
        a = abs(c)
        body = (str(a) if (a != 1 or e == 0) else '') + mon
        terms.append(('-' if c < 0 else '+', body))
    if per_line is None:
        out = ''.join((sg if (i or sg == '-') else '') + b for i, (sg, b) in enumerate(terms))
        return out
    chunks = []
    for i in range(0, len(terms), per_line):
        part = terms[i:i + per_line]
        txt = ''.join((sg if (i or j or sg == '-') else '') + b for j, (sg, b) in enumerate(part))
        chunks.append(txt)
    return chunks


def poly_file(p16, vals):
    ch = poly_tex(p16, 's', per_line=3)
    out = ['% made by make_data.py (sympy); do not edit', r'\begin{align*}', 'P_{16}(s)={}&' + ch[0] + r'\\']
    out += ['&' + c + r'\\' for c in ch[1:-1]] + ['&' + ch[-1] + '.', r'\end{align*}']
    out += [r'\begin{table}[ht]\centering\small',
            r'\caption{Minimal polynomials over $\Q$ of the values that are not integers (sympy, from the closed '
            r'forms; the same polynomials are in the result files of the upper bounds). The value of \case{pr3l3} '
            r'is a root of $P_{16}$ above.}\label{tab:minpoly}',
            r'\begin{tabular}{@{}lll@{}}\toprule', r'case & $s^\ast$ & minimal polynomial\\\midrule']
    for keys, vt in VALUE_TEX:
        mp_ = vals[keys[0]][1]
        for k in keys[1:]:
            assert vals[k][1] == mp_
        out.append(', '.join(rf'\case{{{k}}}' for k in keys) + f' & ${vt}$ & ${poly_tex(mp_, "X")}$' + r'\\')
    out[-1] = out[-1] + r'\bottomrule'
    out += [r'\end{tabular}', r'\end{table}']
    return '\n'.join(out) + '\n'


# ---------- upper-bound configurations (PA2x, 12/08) ----------
def lean_list(text, name):
    """`def name : List ℚ := [(a/b), (c), …]` -> list of Rational (lowest degree first)"""
    m = re.search(r'def %s : List ℚ := \[(.*?)\]' % name, text)
    return [sp.Rational(t.strip().strip('()')) for t in m.group(1).split(',')]


def rat_tex(r):
    if r.q == 1:
        return f'${r.p}$'
    return f'${"-" if r.p < 0 else ""}{abs(r.p)}/{r.q}$'


def conf_file(root16):
    out = ['% made by make_data.py from pp/newsolids/opt2/*.jsonl and lean/PackLean/NS5L/Pr3Root.lean; do not edit']
    # 1. 17 cases: theta* = k pi/720 and the corner sigma of the box of admissible translations
    rows = {}
    for name in ('exact_upper_a.jsonl', 'exact_upper_b.jsonl', 'exact_upper_ns5f.jsonl'):
        for r in jl(name):
            rows[r['key']] = r
    out += [r'\begin{table}[ht]\centering\small',
            r'\caption{The configurations of the seventeen cases with $n=2$ other than \case{pr3l3}, as checked in '
            r'sympy (\cref{sec:upper}). The axis of the piece is the $z$-axis of the cube, a vertex of the polygon '
            r'(for the antiprisms, of the upper polygon) is at angle~$0$ before the turn, and the piece is turned '
            r'about its axis by $\theta^\ast=k\pi/720$. $\sigma$: the corner '
            r'$c=\mathrm{cen}+\sigma\circ d$ of the box of admissible translations (\cref{sec:centre}; '
            r'$d_i=(s^\ast-w_i)/2$) at which the first piece $A=R^\ast K-c$ is placed; the second piece is $-A$. '
            r"active: ``facet'' if $c$ lies on the plane of a facet of $R^\ast K$ (the plane that separates $A$ "
            r"from $-A$), ``width'' if $s^\ast$ is the largest width $w_i$ and $c$ lies strictly outside "
            r'$R^\ast K$. The Lean proofs use other placements with the same active conditions; they are '
            r'described in \cref{sec:upper}.}\label{tab:conf}',
            r'\begin{tabular}{@{}lrrcl@{}}\toprule',
            r'case & $k$ & $\theta^\ast$ & $\sigma$ & active\\\midrule']
    n17 = 0
    for key, _ in VALUES:
        if key == 'pr3l3':
            continue
        r = rows[key]
        k4 = r['theta_deg'] * 4
        say(k4 == int(k4) and r['kind'] in ('face', 'width') and (r['kind'] == 'face') == r['gap_zero'],
            f'{key}: row of the configuration (k is an integer; gap 0 for a facet, positive for a width)')
        sg = ''.join('+' if c > 0 else '-' for c in r['corner'])
        out.append(rf'\case{{{key}}} & ${int(k4)}$ & ${dec(r["theta_deg"])}^\circ$ & $({",".join(sg)})$ & '
                   rf'{"facet" if r["kind"] == "face" else "width"}\\')
        n17 += 1
    say(n17 == 17, f'table tab:conf has {n17} rows')
    out[-1] += r'\bottomrule'
    out += [r'\end{tabular}', r'\end{table}', '']
    # 2. pr3l3: f1, y^, s^ (Pr3Root.lean in Lean) and the interval of z
    lean = read('lean', 'PackLean', 'NS5L', 'Pr3Root.lean')
    L = {n: lean_list(lean, n) for n in ('fA', 'fB', 'YA', 'YB', 'SA', 'SB')}
    zl, zu = (sp.Rational(re.search(r'def %s : ℚ := \((.*?)\)' % n, lean).group(1)) for n in ('zl', 'zu'))
    r3 = sq(3)

    def ev(a, b, z):
        return sum(c * z ** j for j, c in enumerate(L[a])) + r3 * sum(c * z ** j for j, c in enumerate(L[b]))
    say(sp.N(ev('fA', 'fB', zl), 150) < 0 < sp.N(ev('fA', 'fB', zu), 150), 'pr3l3: f1(sqrt3, zl) < 0 < f1(sqrt3, zu) (150 digits)')
    zm = (zl + zu) / 2
    s_mid = sp.N(ev('SA', 'SB', zm), 60)
    say(abs(s_mid - sp.N(root16, 60)) < sp.Float('1e-30'), f'pr3l3: s^(sqrt3, z) is the largest real root of P_16 ({sp.N(s_mid, 12)})')
    y_mid = sp.N(ev('YA', 'YB', zm), 30)
    say(len(L['fA']) == 9 and L['fA'][8] == 1 and len(L['fB']) == 8, 'pr3l3: f1 is monic of degree 8 in z')
    zs = str(zl.p).rjust(36, '0')
    zcommon = ''.join(a for a, b in zip(str(zl.p), str(zu.p)) if a == b) if str(zl.p)[:-1] == str(zu.p)[:-1] else None
    say(zl.q == 10 ** 35 and zu - zl == sp.Rational(2, 10 ** 35) and zcommon is not None, 'pr3l3: the interval of z has width 2e-35')
    zdig = zs[0] + '.' + zs[1:]
    out += [r'\begin{table}[ht]\centering\footnotesize',
            r'\caption{The configuration of \case{pr3l3} in Lean (\leanfile{NS5L/Pr3Root}): the coefficients of '
            r'$f_1(\sqrt3,z)=\sum_j(a_j+b_j\sqrt3)z^j$ (\code{f1}), of $\hat y(z)=\sum_j(a_j+b_j\sqrt3)z^j$ '
            r'(\code{Yh}) and of $\hat s(z)=\sum_j(a_j+b_j\sqrt3)z^j$ (\code{Sh}). The root $z$ of $f_1$ is taken in '
            rf'$[z_l,z_u]$ with $z_l={zdig}$ and $z_u=z_l+2\cdot10^{{-35}}$ (\code{{zl}}, \code{{zu}}); the rotation '
            r'is $R(q)$ with $q=(1,-\hat yz,\hat y,z)$, and the side is $s=\hat s$. Numerically '
            rf'$\hat y={str(sp.N(y_mid, 10))}\ldots$ and $\hat s={str(sp.N(s_mid, 10))}\ldots$'
            r'}\label{tab:pr3l3conf}',
            r'\setlength{\tabcolsep}{4pt}',
            r'\begin{tabular}{@{}rrrrrrr@{}}\toprule',
            r' & \multicolumn{2}{c}{$f_1$} & \multicolumn{2}{c}{$\hat y$} & \multicolumn{2}{c}{$\hat s$}\\',
            r'$j$ & $a_j$ & $b_j$ & $a_j$ & $b_j$ & $a_j$ & $b_j$\\\midrule']
    for j in range(9):
        cells = [rat_tex(L[n][j]) if j < len(L[n]) else '' for n in ('fA', 'fB', 'YA', 'YB', 'SA', 'SB')]
        out.append(f'${j}$ & ' + ' & '.join(cells) + r'\\')
    out[-1] += r'\bottomrule'
    out += [r'\end{tabular}', r'\end{table}', '']
    # 3. pr5l3 n=3: centres of the pentagons and tan(a/2)
    pl = [r for r in jl('plateau_upper.jsonl') if r['case'] == 'pr5l3incub_n03'][-1]
    say(pl['ok'] and len(pl['pieces']) == 3, 'pr5l3 n=3: row of plateau_upper (3 pentagons)')
    out += [r'\begin{table}[ht]\centering\small',
            r'\caption{The three pentagons of the configuration of \case{pr5l3incub\_n03} in the Python computation '
            r'(\cref{sec:upper}), in the square $[-\frac32,\frac32]^2$: centre $(c_x,c_y)$, and $t=\tan(a/2)$ for the '
            r'direction $a$ of one vertex (the vertices are at the directions $a+72^\circ k$ from the centre, at '
            r'distance $R_5$). $a$ is given to four decimals.}\label{tab:pr5l3conf}',
            r'\begin{tabular}{@{}lrrrr@{}}\toprule',
            r'pentagon & $c_x$ & $c_y$ & $t$ & $a$\\\midrule']
    for i, p in enumerate(pl['pieces']):
        t = sp.Rational(p['t'])
        a = sp.N(2 * sp.atan(t) * 180 / sp.pi, 30)
        out.append(rf'$P_{i + 1}$ & {rat_tex(sp.Rational(p["c"][0]))} & {rat_tex(sp.Rational(p["c"][1]))} & '
                   rf'{rat_tex(t)} & ${float(a):.4f}^\circ$\\')
    out[-1] += r'\bottomrule'
    out += [r'\end{tabular}', r'\end{table}']
    return '\n'.join(out) + '\n'


# ---------- numbers of leaves of the trees in Lean (PA2x, 12/08) ----------
# case -> [(folder in NS5L, name of the facet)]. ap6 has no tree
TREES = [
    ('pr3', [('Pr3l1Side', 'side'), ('Pr3l1Cap', 'cap')]), ('pr3l3', [('Pr3l3Side', 'side'), ('Pr3l3Cap', 'cap')]),
    ('pr5', [('Pr5', 'side')]), ('pr5l15', [('Pr5l15Side', 'side'), ('Pr5l15Cap', 'cap')]),
    ('pr5l2', [('Pr5l2Side', 'side'), ('Pr5l2Cap', 'cap')]), ('pr5l3', [('Pr5l3Side', 'side'), ('Pr5l3Cap', 'cap')]),
    ('pr6l15', [('Pr6l15', 'side')]), ('pr6l2', [('Pr6l2Side', 'side'), ('Pr6l2Cap', 'cap')]),
    ('pr6l3', [('Pr6l3Side', 'side'), ('Pr6l3Cap', 'cap')]), ('pr8l15', [('Pr8l15', 'side')]),
    ('pr8l2', [('Pr8l2', 'side')]), ('pr8l3', [('Pr8l3Side', 'side'), ('Pr8l3Cap', 'cap')]),
    ('pr12l3', [('Pr12l3', 'side')]), ('ap4', [('Ap4', 'triangle')]), ('ap5', [('Ap5', 'triangle')]),
    ('ap8', [('Ap8G', 'widths only')]), ('ap12', [('Ap12Side', 'triangle'), ('Ap12Cap', '$12$-gon')]),
]
NEAR_CASES = {'pr3', 'pr3l3', 'pr5l15', 'pr5l2', 'pr6l2', 'pr6l3', 'pr8l3'}


def tree_counts(folder):
    d = os.path.join(ROOT, 'lean', 'PackLean', 'NS5L', folder)
    cnt = {k: 0 for k in 'SDFWNT'}
    info = {}
    for f in sorted(os.listdir(d)):
        if not f.endswith('.lean'):
            continue
        with open(os.path.join(d, f), encoding='utf-8') as fh:
            t = fh.read()
        for k in re.findall(r'^\s*\.([SDFWNT]) ', t, re.M):
            cnt[k] += 1
        for key in ('rn', 'rd'):
            m = re.search(r'^\s*%s := (\d+)' % key, t, re.M)
            if m:
                info[key] = int(m.group(1))
        m = re.search(r'def nearsL[^\n]*:= \[\n(.*?)\n\]', t, re.S)
        if m:
            info['nears'] = len([ln for ln in m.group(1).split('\n') if ln.strip().startswith('[')])
    return cnt, info


def trees_file():
    out = ['% made by make_data.py from lean/PackLean/NS5L/*/ (token counts); do not edit']
    nrow = 0
    for key, trees in TREES:
        for folder, facet in trees:
            cnt, info = tree_counts(folder)
            leaves = sum(cnt[k] for k in 'DFWNT')
            say(leaves == cnt['S'] + 1, f'{key}/{folder}: {leaves} leaves = {cnt["S"]} splits + 1')
            if folder.endswith('Side') and key in NEAR_CASES:
                say(info.get('rn') == 49 and info.get('rd') == 1000 and info.get('nears') == 192 and cnt['N'] > 0,
                    f'{key}/{folder}: near radius 49/1000, 192 matrices of images, leaves N present')
            else:
                say(cnt['N'] == 0, f'{key}/{folder}: no leaves N')
            cell = [num(cnt[k]) if cnt[k] else '--' for k in 'FWNTD']
            out.append(rf'\case{{{key}}} & {facet} & ' + ' & '.join(f'${c}$' if c != '--' else c for c in cell)
                       + rf' & ${num(cnt["S"])}$\\')
            nrow += 1
    say(nrow == 26, f'table tab:trees has {nrow} rows')
    return '\n'.join(out) + '\\bottomrule\n'


def main():
    only_check = '--check' in sys.argv[1:]
    check_poly_sources()
    p16, root16 = check_poly_facts()
    vals = minpolys(root16)
    if os.path.exists(os.path.join(HERE, 'p2.tex')):
        check_results_table(vals)
    else:
        print('skipped: table tab:results (p2.tex, the source of the paper, is not in this repository)')
    files = {'gen_box.tex': box_rows(), 'gen_poly.tex': poly_file(p16, vals), 'gen_conf.tex': conf_file(root16),
             'gen_trees.tex': trees_file()}
    for name, text in files.items():
        path = os.path.join(HERE, name)
        old = open(path, encoding='utf-8').read() if os.path.exists(path) else None
        if only_check:
            say(old == text, f'{name} is what the present data give')
        elif old != text:
            with open(path, 'w', encoding='utf-8', newline='\n') as f:
                f.write(text)
            print('wrote', path)
    print(f'{len(bad)} do not agree' if bad else 'everything agrees')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
