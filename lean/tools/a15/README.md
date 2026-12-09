# The tetintet equality in Lean (`PackLean/A15/`)

`PackLean.A15.tetintet_n02_eq_one : PackLean.Formal.tetintet_n02_eq_one` proves that the minimal edge of a regular tetrahedron holding two unit-edge regular tetrahedra is exactly the root s₀ of the quintic of the paper (Table 2):

```lean
def tetintetP (s : ℝ) : ℝ := 576 * s ^ 5 - 2112 * s ^ 4 + 2528 * s ^ 3 - 1296 * s ^ 2 + 231 * s + 19

def tetintet_n02_eq_one : Prop :=                                  -- PackLean/Formal/SpecEqTet.lean
  ∃ s ∈ Set.Icc (19535 / 10000 : ℝ) (19536 / 10000),
    tetintetP s = 0 ∧ IsMinEdge tet tet 2 s ∧
      ∀ t ∈ Set.Icc (19535 / 10000 : ℝ) (19536 / 10000), tetintetP t = 0 → t = s
```

that is: P has a root s in [1.9535, 1.9536], it is the only root of P there, and s is the minimal edge (s₀ = 1.95356424456158…). `SpecEqTet.lean` imports `Formal/Spec.lean` and does not change it. It also states the two forms used for `dodintet` (`tetintet_n02_eq_root`: every root of P in the interval is the minimal edge; `tetintet_n02_eq_unique`: the `∃!` form); `PackLean.A15.tetintet_n02_eq` proves both.

The proof is checked by the Lean kernel only (`decide +kernel`, no `native_decide`): `#assert_std_axioms` in `A15/Main.lean` stops the build unless the axioms of both theorems are only `propext`, `Classical.choice`, `Quot.sound`.

**What the Lean theorems do not say.** Reflections are not allowed (`IsMinEdge`, not `IsMinEdgeRefl`; `Formal/Refl.lean` shows that they change no value). Uniqueness of the optimal configuration, the irreducibility of P and which of its real roots s₀ is (the side remarks of Table 2) are not stated.

`PackLean.lean` (the root of the default build) does not import `A15`; build `PackLean.A15.Main` as below.

## How the proof is organised

| part | modules | role |
|---|---|---|
| statement | `Formal/SpecEqTet.lean` | `tetintetP`, the three forms of the claim |
| field | `GCore.lean`, `GRoot.lean`, `Poly6.lean` | g: a root of the quintic Q5 in an interval of width 2⁻²⁰⁰ (only `Q5(g) = 0` and the interval are used); elements of ℚ(g) = ℚ(s₀) as integer polynomials in g over a positive denominator |
| constants | `ConstsX.lean`, `ConstsData.lean` (generated) | s₀, a0, a1 and the seven local centres as polynomials in g; `P_s0X` (P(s₀) = 0 by a stored cofactor), `root_unique` (P′ has no zero on the interval) |
| far part | `FarCore.lean`, `FarKD.lean`, `FarSound.lean`; generated `K/Far*`, `K/FarData.lean` | the far boxes of the equality certificate `d40x_far` (227,775 leaves) checked again with rational bounds on both sides of κ (2⁻¹⁰³ to 2⁻¹⁰⁰ from the exact values): `far_certX` |
| local part | `LocCore.lean`, `LocTab.lean`, `LocSur.lean`, `LocCen.lean`, `LocSound.lean`, `LocHyp.lean`, `LocGlue.lean`, `Pre.lean`; generated `K/Loc*`, `K/Tab*`, `K/Ents*`, `K/Items*`, `K/Sur*`, `K/LocData.lean` | the 28,946 local leaves of `d40x_local` on the 53 faces of the seven centres, with the polynomials in g: `hlocA`, `hlocB` |
| upper bound | `UpperX.lean`, `UpperData.lean` (generated) | two tetrahedra fit at s₀ (exact): 48 rows, each Q5 times a stored cofactor or ≤ 0 by interval arithmetic in g |
| glue | `CubeX.lean`, `TetScale.lean`, `MainCert.lean`, `Main.lean` | lower bound `tet_cert` from the far and local parts, plus the upper bound, gives `IsMinEdge tet tet 2 s₀` |

## Generated files and `rebuild.py`

The 250 generated files are stored: `A15/ConstsData.lean` (`export_consts.py`), `A15/UpperData.lean` (`export_upper.py`) and the 248 files of `A15/K/` (`export_k.py`; `K/items.txt` is the build list). They are written from the certificate files `certificates/d40x_far.boxes.jsonl.gz` and `certificates/d40x_local.leaves.jsonl.gz` (in the authors' working tree `pp/global_opt/`, with the helper module `stage0.py` in `pp/a15/`; here it is next to the generators) and the tables of the local centres printed by `tab_print.lean`. `sha256_a15.txt` lists the SHA-256 of these inputs and of the 250 files.

```
python -X utf8 lean/tools/a15/rebuild.py --check-sha    # inputs and stored files against sha256_a15.txt (seconds)
python -X utf8 lean/tools/a15/rebuild.py --only tabs    # tab_print.lean again, compared (about 10 s)
python -X utf8 lean/tools/a15/rebuild.py --only export  # the three generators into lean/.lake/a15_rebuild/A15, compared (about 25 s)
python -X utf8 lean/tools/a15/rebuild.py                # all stages: tabs, export, build, final, axioms
```

The generators write into a scratch directory (environment variable `A15_OUT`), not into `PackLean/A15`, so a regeneration never touches the stored files. On 2026-12-06 all 250 regenerated files and the table file matched the list byte for byte.

Build times on the authors' machine (Ryzen 7 5800X, 64 GB): the 245 modules of `K/items.txt` took 19.2 h of one module at a time in sum (the longest 20 min, peak RSS at most 5.3 GB each); `rebuild.py` builds them one per `lake build` call. After them, `lake build PackLean.A15.Main` took a few minutes, with a peak of 17.8 GB for `K/LocData.lean` (with `Pre` and `LocGlue` beside it) and about 10 GB for `MainCert` and `Main`. Do not build `Main` beside other heavy Lean jobs with less than about 24 GB free. In the build of 2026-12-07/08 in a copy of the bundle, where the modules outside `K/items.txt` were also built one `lake build` call each, the process tree peaked at about 10.2 GB in all (the 17.8 GB above did not recur), and the 245 modules took 14.8 h in sum.

Design and reviews (in the authors' working tree): `plan/A15_design.md`, `plan/A15_review.md`, `plan/A15r_review.md`.
