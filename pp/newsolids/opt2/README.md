# The Python computation for prisms and antiprisms in a cube

These scripts and result files belong to the second paper (`paper/p2`): the minimal edge of a cube that contains $n$ copies of a regular prism (base edge 1, height as given by the case) or antiprism (all edges 1), for 18 cases with $n=2$ and 3 "plateau" cases with $n=3,4$. The scripts are English copies of the authors' working files: only comments, docstrings and printed strings were translated, and a few file paths were made relative (listed at the end). The result files are the original records; only Japanese strings in them were translated, no number was changed.

**What this is not.** The theorems of the paper are the Lean theorems in `lean/PackLean/NS5L/`; they do not use anything in this directory. This computation was made before the Lean proofs and is a second computation of the same values. It was written by Claude (Anthropic) and reviewed only in part, by another Claude model; no human and no third party has reviewed it.

## The argument in short

Centre lemma: if, for every rotation and translation that put the piece into the cube of side $s$, the centre of the cube lies in the interior of the piece, then two pieces do not fit. For a fixed rotation $R$ the admissible translations form a box, so the condition is one inequality $g_k(R,s)<0$ for each facet $k$, or "some width of $RP$ exceeds $s$" (the piece cannot be placed at all). `centre_iv.py` states this in full.

For each case with $n=2$:

1. **Upper bound.** A configuration of two pieces at $s^\ast$ itself, checked in exact numbers with sympy (`exact_upper.py`); for `pr3l3` in intervals around a root isolated by Krawczyk's method (`pr3l3_cert.py exact`).
2. **Lower bound, far region.** Boxes that cover the rotations modulo the rotation group of the cube, at $s_0$ = a floating-point upper bound of $s^\ast$, with a neighbourhood of the images of the optimal rotation $R^\ast$ removed (`outer_iv*.py`, `outer_w*.py`, `pr3l3_cert*.py outer`).
3. **Lower bound, neighbourhood of $R^\ast$.** A local lemma in coordinates in which the terms of equality cancel exactly (`local_iv.py`, `local_w.py`, `pr3l3_cert*.py local`).

The lower bounds of the plateau cases follow from the centre lemma for $n=2$; their upper bounds are in `plateau_upper.py`. Case names: `pr{n}l{L}` is the prism over a regular $n$-gon with height $L$ (`l15` is $3/2$, no `l` is height 1), `ap{n}` the antiprism; the suffix `incub_n02` of the paper is left out.

## Which file gives which number of the paper

| in the paper | script | result file |
|---|---|---|
| far region, 17 cases | `outer_iv_ns5f.py`, `outer_w_ns5f.py` (commands in `run_outer_ns5f.sh`) | `outer_runs_ns5f.jsonl` |
| far region, `pr3l3` | `pr3l3_cert_pa2g.py outer 0.05` | `pr3l3_runs_pa2g.jsonl` |
| neighbourhood, 17 cases | `local_iv.py`; `local_w.py` for `pr5l3` and `ap12` | `local_runs_{a,b,c,d}.jsonl` |
| neighbourhood, `pr3l3` | `pr3l3_cert_ns5g.py local 0.05` | `pr3l3_runs_ns5g.jsonl` |
| upper bound, 17 cases | `exact_upper.py` | `exact_upper_{a,b}.jsonl`, `exact_upper_ns5f.jsonl` |
| upper bound and equation of $s^\ast$, `pr3l3` | `pr3l3_cert.py exact`, `pr3l3_cert_ns5g.py factors`, `pr3l3_cert_ns5k.py kint` and `roots` | `pr3l3_runs.jsonl`, `pr3l3_runs_ns5g.jsonl`, `pr3l3_runs_ns5k.jsonl`, `pr3l3_box.pkl` |
| upper bounds, $n=3,4$ | `plateau_upper.py` | `plateau_upper.jsonl` |
| all tables of the appendix on case data | `paper/p2/make_data.py` | reads the files above and `lean/PackLean/NS5L/` |

For `pr3l3`, $s^\ast$ is the largest real root of

**36922775409 s¹⁶ − 1469419328832 s¹⁴ + 24279313097620 s¹² − 216509009778208 s¹⁰ + 1134014707688278 s⁸ − 3540332536407936 s⁶ + 6309122517499572 s⁴ − 5684741710289568 s² + 1853020188851841 = 0**

(`make_data.py` reads this line and compares it with the other places where the polynomial is written.)

## Versions of the same script

The earlier files were kept when something was corrected, so some scripts exist in several copies.

| suffix | what changed |
|---|---|
| none | first version |
| `_ns5f` | after the first review: the enclosure of vertex coordinates equal to 0, the gaps of 1 ulp in the initial grid, the width of the removed tube written to the result file |
| `_ns5g`, `_ns5k`, `_pa2g` (`pr3l3` only) | `_ns5g`: precision set before the box is read, every factor counted with exact root counts; `_ns5k`: also writes the Krawczyk intervals; `_pa2g`: the gaps of the initial grid closed |
| `_h1h` | a later rerun with `centre_iv.py` in its present form and the grid corrected; `h1h_compare.py` compares it with the run before it (`outer_runs_ch1g.jsonl`, `centre_iv_ch1g.tsv`) |

`centre_iv.py` itself was corrected later (the enclosure of coordinates equal to 0 and a check of the list of facets), so `centre_iv_0.tsv` and `centre_iv_1.tsv` were made with an earlier state of it. The files `centre_iv_*.tsv` check the weaker claim at $s_0=s^\ast-\varepsilon$ over all rotations; the paper does not need them.

Two kinds of rows do not belong to the table above. The `pr3l3` row of `exact_upper_a.jsonl` (value 3) is the value for the prism with its axis parallel to an edge of the cube, not $s^\ast$, which is about 2.67509 and is reached with a tilted axis. The rows `pr8` (value $1+\sqrt2$) in the `outer_runs_*.jsonl` files are a calibration case, for which a Lean proof by others already existed; it is not one of the cases of the paper.

Some rows of the result files have `"ok": false`. They are runs that did not finish with the first choice of coordinates (later rows or files have the accepted run) or controls, in which a check was weakened on purpose to see that it then fails.

## How to run

The records were made with Python 3.10.5, numpy, scipy, sympy and mpmath (versions in `requirements.txt` at the root; mpmath comes with sympy). From this directory:

```
python -X utf8 exact_upper.py ap6                      # upper bound; a second
python -X utf8 local_iv.py ap6 60 point 0.05           # neighbourhood; a second
python -X utf8 outer_iv_ns5f.py ap6 60 point 0.05      # far region; a second
python -X utf8 pr3l3_cert_ns5g.py local 0.05
python -X utf8 pr3l3_cert_pa2g.py outer 0.05           # about 12 seconds
```

The arguments of every recorded run are in the rows of the result files (`key`, `kth`, `kind`, `rho0`, `zw`). The far region of the 17 cases takes about 11 minutes in all on one core; the local lemmas take from a second to about an hour (`pr8l3`), almost all of it exact algebra in sympy. Several scripts **append** to their result file (`pr3l3_cert*.py`, `plateau_upper.py`, `centre_iv_all.py`, `ch1g_rest.py`, `h1h_eps.py`, and the two shell scripts): run them in a copy of this directory to keep the records as they are.

From the root of the repository, `python -X utf8 paper/p2/make_data.py` writes the tables and compares the numbers. Here it skips two comparisons, and says so: with the source of the paper (`p2.tex`), and with the list `Ql` in a Lean test file, neither of which is in this repository. It needs about a minute.

## Level of proof

- The interval arithmetic is on floating-point numbers, widened outwards by 1 ulp after every operation; it relies on IEEE rounding in numpy, not on a verified library.
- In the local lemmas the vertices and coefficients are 50-digit values of sympy with a margin of $10^{-45}$. The margin is taken for granted, not proved.
- Equalities in the upper bounds are decided by minimal polynomials in sympy; for `pr3l3` the zero terms are polynomial identities (`pr3l3_const_ident.py`).
- Active facets and vertices are selected in floating point and then checked. A wrong selection makes a run fail; it cannot make it accept.

## Names in the comments

`NS5`, `NS5c` to `NS5k`, `CH1`, `PA2`, `B3`, `B7` and similar names are the authors' internal names of tasks and reviews (the reviews are listed in `docs/review_log.md`). Dates are month/day of 2026. `centre_probe` and `pr3l3_exact.py` are exploratory floating-point scripts that are not included; they only supplied starting values. `n02_flags.tsv` lists, for the catalogue's records, whether $K=-K$ and the side of the recorded configuration.

## Differences from the working files

Apart from the translated text, the code differs from the authors' files only in these places (compared token by token): absolute paths replaced by paths relative to the script in `pr3l3_const_ident.py`, `roots_check.py` and the two shell scripts; `roots_check.py` moved into this directory and the call in `pr3l3_cert_ns5k.py` changed to match; and the two comparisons of `paper/p2/make_data.py` that are skipped when their file is absent.
