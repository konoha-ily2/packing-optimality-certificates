# Lean: formal proofs of the n = 2 cases (v1.0, with the additions of v1.1.0 to v1.3.0 and v1.5.0), of 21 prisms and antiprisms in a cube (v1.4.0), and the re-check of the arithmetic

A Lean 4 project (`leanprover/lean4:v4.36.0-rc2`, see `lean-toolchain`; Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`, see `lake-manifest.json`). It holds three different things:

1. **Formal proofs of the 19 n = 2 cases (v1.0, `PackLean/Formal/`).** The claims are stated in `PackLean/Formal/Spec.lean` and proved by the last theorem of each case module (`<case>_n02_proof`); `PackLean/Formal/N2All.lean` proves their conjunction `n2_all`. These proofs are checked by the Lean kernel (`decide +kernel` and ordinary proofs): `#assert_std_axioms` (`PackLean/AxiomAudit.lean`, which stops the build otherwise) is applied to each of the 19 main theorems and to `n2_all`, and sixteen of them and `n2_all` are also printed by `#print axioms` (not `dodintet`, `octintet`, `tetintet`); only the three standard axioms `propext`, `Classical.choice`, `Quot.sound` appear (no `Lean.ofReduceBool`, so no `native_decide`). Some imported data modules of the re-check below (27 files) also contain `native_decide` theorems; the main theorems use their definitions only. See [Formal proofs (v1.0)](#formal-proofs-v10) below.
2. **The re-check of the arithmetic of the certificates (v0.1.0–v0.3.0, and the additions of v1.0.0).** It imports nothing outside Lean core: no Mathlib, Std or Batteries (only the formal proofs use Mathlib). **It checks arithmetic only**; what it does not check is listed in [docs/verification.md §6](../docs/verification.md#what-lean-does-not-check). The $n=2$ certificates are proved with `native_decide`, which trusts the Lean compiler; the $n=3$–$5$ substitutions (`PackLean/Plateau/`) and the v1.0.0 upper bounds of octincub_n09 and dodinico_n13 (`PackLean/D87Oct/`, `PackLean/D87Dod/`) use `decide +kernel` only.
3. **Formal proofs of the 21 cases of the second paper (v1.4.0, `PackLean/NS5L/`).** The minimal edge of a cube that contains 2 (18 cases), or 3 or 4 (3 cases), copies of a regular prism (base edge 1, height as given by the case) or antiprism (all edges 1). `PackLean/NS5L/All.lean` imports the 21 main theorems and prints their axioms: only `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`. See [Added in v1.4.0](#added-in-v140).

### Which target builds what

The four main entry points build different things; none of them includes another. The first three are run as `python build.py <target>` in `lean/`, the fourth (v1.4.0) with `lake build`. Every target of `build.py` prints one line per module (`passed` or `FAILED`) and the axiom lines of the theorems it checks, and ends with `== k/k as expected, … s total` and exit code 0 on success (exit code 1 otherwise). The times and memory are those of the authors' machine (64 GB RAM).

| target | what it builds | before it | success | time and memory (authors' runs) |
|---|---|---|---|---|
| `all` | the arithmetic re-check of the certificates of the 19 $n=2$ cases and of `tetintet_n05` (`native_decide`; not the formal proofs), then the `#print axioms` summaries | `elan` only (no Mathlib is imported) | `== k/k as expected`, exit code 0 | about 40 s to about 80 min per case, several hours in all (see [Build](#build)) |
| `formal` | the formal proofs of the 19 $n=2$ claims of `Spec.lean`: 20 explicit targets, the 19 case modules and `N2All` (`Spec` is built as their dependency; the recorded build of `build_log.txt` also ran `Spec` as a target of its own, hence "21 targets" there) | steps 1–5 of [Formal proofs (v1.0)](#formal-proofs-v10): Mathlib cache, then writing the 258 generated dodintet modules (about 9.5 hours, up to about 30 GB) | `== 20/20 as expected`, exit code 0, and only `propext`, `Classical.choice`, `Quot.sound` in every axiom line | 35–292 s per target; peak 15.6–26.3 GB one target at a time |
| `eqs0` | v1.3.0: for `cubindod`, `icoinico`, `dodindod`, `octinoct`, the minimal edge is a root of the polynomial of the paper in the enclosure (`Formal/Cases/EqS0.lean`, 934 modules of `PackLean` in its closure) | Mathlib cache (`lake exe cache get`); does **not** need the 258 generated modules | `== 424/424 as expected`, exit code 0, and the axiom lines of the four `…_eq_poly_proof` theorems list only the three standard axioms | about 181 hours of CPU time in sum; one far module of `Dodindod` needs about 24 GB (see [Added in v1.3.0](#added-in-v130)) |
| `lake build PackLean.NS5L.All` (not a target of `build.py`) | v1.4.0: the 21 prism and antiprism cases (765 modules of `PackLean` in the closure, 743 of them in `NS5L/`) | Mathlib cache (`lake exe cache get`); does **not** need the 258 generated modules | exit code 0, and every `depends on axioms` line lists only the three standard axioms | 765 modules, about 14 hours of module time in sum (about 6 hours with three modules at a time); peak 18.9 GB (`NS5L.All`) |

The other targets are smaller: `tets` and `sc1` (second proofs, v1.2.0), `tetm` (third proofs of two cases, v1.5.0; 492 explicit targets; a separate build of the full 615-module closure summed to 8.65 hours of per-module elapsed time, about 4.5 hours for its far modules, with a peak of 10.9 GB for one module), `plateau`, `d87`, `inject` (injected errors) and the single cases of the re-check; the equalities of `dodintet` and `tetintet` are built by `tools/a9q/rebuild_x.py` and `tools/a15/rebuild.py` ([Added in v1.1.0](#added-in-v110), [Added in v1.2.0](#added-in-v120)). Building `formal` does not build the Lean additions of v1.1.0 to v1.3.0, and building those does not build `formal`. The authors have built `formal` in their working tree only, not from this copy of the repository ([Source identity](#source-identity)); `eqs0`, `tets`, the `A15` equality and `NS5L.All` were built in a copy of this bundle.

## Layout

| path | content |
|---|---|
| `PackLean/D28/Core.lean` | hand-written checker shared by all cases: field elements of Q(√p₁, √p₂, …), lower bounds with 2^-120 enclosures, tree walking, the tetrahedral far/local checks |
| `PackLean/D16/Core.lean` | hand-written checker for `d16d_*` (icoincub, dodinico, icoinoct; constants checks of cubinoct) |
| `PackLean/D16/CoverCore.lean` | hand-written checker for `d16_cover_*` (cubinoct) |
| `PackLean/D16/{IcoOct,IcoCub,DodIco,CubOct}/` | exported data and theorems per case (`Data`, `Tok*`/`CoverTok*` tree chunks, `Far`/`CoverFar`, `Local`/`CoverLocal`, `Consts`) |
| `PackLean/D28/{Ico,Cub}/` | exported data and theorems (`Data`, `Far000…`, `Far`, `Local`, `Consts`) |
| `PackLean/D16/{IcoDod,OctDod}/`, `PackLean/D16/AxiomsB2.lean` | icoindod, octindod (v0.2.0), checked by the unchanged `D16/Core.lean`; Q(√2, √5) as four components with generators `ps := [5, 2]` |
| `PackLean/D30/` | cubinico (v0.2.0), also checked by `D16/Core.lean`; the stored local certificate is exported as it is |
| `PackLean/D31/` | octintet (v0.2.0): hand-written integer-only `Core.lean`, exported `Data`, `Consts`, `Far000…Far026`, `Far`, `LocJ*`, `LocC*`, `Local`, `Axioms`, `Kernel/` (trials), `Test/` |
| `PackLean/D30S3/` | octinico (v0.3.0, the tube): hand-written `Core.lean` on top of the unchanged `D16/Core.lean` (tube far test `insideTube`, tube local check `localOkT` with weighted + lifted leaves, stage-3 constants), exported `Data`, `Tok000`, `Far`, `Local`, `Consts`, `Axioms`, `Kernel/` (trials), `Test/` (16 injected errors) |
| `PackLean/D40/` | tetintet (v0.3.0): hand-written integer-only `Core.lean`, exported `Data`, `Consts`, `Far000…Far065`, `Far`, `Loc00…Loc06`, `Local`, `Axioms`, `Kernel/` (trials), `Test/` (14 injected errors) |
| `PackLean/D37N05/` | tetintet_n05 (v0.3.0): hand-written integer-only `Core.lean` (based on D40), exported `Data`, `Consts`, `Far000…Far097`, `Far`, `Loc00…Loc03`, `Local`, `Axioms`, `Test/` (16 injected errors) |
| `PackLean/D45DT/` | dodintet (v0.3.0): hand-written `Core.lean` (on top of `D28/Core.lean`), exported `Data`, `Far000…Far050`, `Far`, `Local`, `Consts`, `Axioms`, `Test/` (13 injected errors) |
| `PackLean/D30X/` | dodincub (`Cub/`) and dodinoct (`Oct/`) (v0.3.0), checked by the unchanged `D16/Core.lean`; the stored local certificates (single candidates only) are exported as they are; `Test/` (9 injected errors each) |
| `PackLean/Plateau/` | n = 2..5 in a tetrahedron (v0.2.0): `Core.lean` (Q(√d) as integer pairs), `Data`, `Ico`, `Oct`, `N5Data`, `N5` (upper bounds), `N5EndCore`, `N5End` (lower bound, hand-written), `Axioms`, `N5Axioms`, `Test/` |
| `PackLean/D16/Axioms.lean`, `PackLean/D28/{Ico,Cub}/Axioms.lean` | `#print axioms` of the top-level theorems |
| `PackLean/D16/Test/`, `PackLean/D28/Test/` | injected-error certificates (must fail to build) |
| `PackLean/D16/IcoOct/Kernel.lean`, `PackLean/D28/Ico/Kernel/` | optional trials with `decide +kernel` on parts of the data (see docs/verification.md §6) |
| `tools/export_d16.py`, `tools/export_d28.py`, `tools/export_d16e.py`, `tools/export_d30.py`, `tools/export_d31.py`, `tools/export_plateau.py`, `tools/export_d30s3.py`, `tools/export_d40.py`, `tools/export_d30x.py`, `tools/export_d37n05.py`, `tools/export_d45dt.py`, `tools/export_d44.py` (v1.0.0) | exporters: write the data files from the Python records (never edited by hand) |
| `build.py` | builds one case module by module |
| `PackLean/D44/{Cubindod,Icoinico,Dodindod,Octinoct}/` | the four enclosures added in v1.0.0 (cubindod, icoinico, dodindod, octinoct; 9 matching digits): exported `Data`, `Tok*`, `Far`, `Local`, `Consts`, `Axioms` (`native_decide`), `Test/` (23 injected errors, 27 targets that must fail); `PackLean/D44/Core.lean` hand-written. The kernel-only parts `K/`, `KL/`, `KR/`, `KLocal.lean`, `KSegQ.lean` belong to the formal proofs |
| `PackLean/D87Oct/Arith.lean`, `PackLean/D87Dod/Arith.lean` | v1.0.0: exact upper-bound placements of octincub_n09 and dodinico_n13 (`decide +kernel`, integers only) |
| `PackLean/Formal/` | v1.0: the formal proofs (131 modules in the import closure of `N2All`: hand-written semantics and bridges, `Spec.lean`, `Cases/` 32 modules; 113 of the 131 are hand-written, the other 18 are generated: the 13 `Cases/*Data`, `PolytopeData`, `TetData`, and the case modules `CubTet`, `IcoTet`, `TetTet`) |
| `PackLean/D16/Kernel*.lean`, `PackLean/*/K/`, `*/KL/`, `*/KR/`, `PackLean/D28/{FarSeg,LocalSeg,UpperCore}.lean`, `PackLean/D31/{FarSeg,LocalSeg,Upper,UpperCore}.lean`, `PackLean/D40/{FarSeg,LocalSeg}.lean`, `PackLean/D45DT/{CoreL,KSegL,LeafN}.lean`, `PackLean/E3f/`, `PackLean/E3h/`, `PackLean/E3i/`, `PackLean/Kernel/`, `PackLean/AxiomAudit.lean` | v1.0: kernel-only (`decide +kernel`) versions of the certificate trees and their segment checkers, imported by the formal proofs |
| `tools/export_d28_far_k.py`, `export_d28_kernel.py`, `export_d28_local_k.py`, `export_d28_upper.py`, `export_d31_upper.py`, `export_d40_k.py`, `export_kernel_far.py`, `export_formal_cases.py`, `export_formal_poly.py`, `export_tet_cases.py`, `e3g_gen_d44.py`, `e3g_gen_d30s3.lean`, `e3g3_gen_d45dt.lean`, `formal_src/export_d16.py`, `formal_src/export_d31.py` | v1.0: the generators of the kernel-only modules, as they were run (which tool wrote which modules is recorded in the authors' working notes, which are not part of this repository). `formal_src/` holds the working versions of two exporters whose v0.3.0 English versions keep their names in `tools/` |
| `tools/e3i/`, `tools/e3h/export_dt_seg.py`, `tools/check.py` | v1.0: rebuilding the 258 generated dodintet modules of `PackLean/E3i/{Gen,Bun,NT}/` (not in this bundle, 223 MB): `tools/e3i/README.md`, `rebuild.py`, the SHA-256 lists `export_meta_kernel.json` (Gen) and `sha256_bun_nt.txt` (Bun, NT) |
| `PackLean/Formal/SpecEq.lean`, `PackLean/A9q/`, `tools/a9q/` | v1.1.0: the dodintet equality `IsMinEdge dod tet 2 s₀` (see [Added in v1.1.0](#added-in-v110)); 330 of its modules are generated and not stored (`tools/a9q/README.md`) |
| `PackLean/P1k/`, `PackLean/RD2/Ca*.lean` | v1.1.0: the far region of cubindod, icoinico, dodindod and octinoct at the equality target (`far_eq`) |
| `PackLean/Formal/Refl.lean` | v1.1.0: allowing reflections does not change any value (`isMinEdgeRefl_iff`) |
| `PackLean/A9q/RootP*.lean`, `PackLean/A15/`, `PackLean/Formal/SpecEqTet.lean`, `PackLean/A12/Poly1*.lean`, `tools/a15/` | v1.2.0: the dodintet equality for the root of P, and the tetintet equality (see [Added in v1.2.0](#added-in-v120)) |
| `PackLean/Formal/SpecSound.lean` | v1.2.0: 35 theorems on the five vertex sets of `Spec.lean` (see [Added in v1.2.0](#added-in-v120)) |
| `PackLean/D28/{CoreS.lean,IcoS,CubS}`, `PackLean/Formal/TetFarKDS.lean`, `Formal/Cases/{IcoTetS,CubTetS}.lean` | v1.2.0: the second proofs of icointet and cubintet |
| `PackLean/Review150/`, `PackLean/D44/*/KR/Far*_q*.lean`, `PackLean/D44/*/KC/`, `Formal/Cases/{CubDodRC,IcoIcoC,DodDodC,OctOctC}.lean`, `PackLean/SC1/` | v1.2.0: the far segments of the four enclosures through chunks (route of the review of platonic-packing#150) |
| `PackLean/A12/` (except `Poly1*.lean`), `PackLean/Formal/SpecEqS0.lean`, `PackLean/Formal/Cases/EqS0.lean`, `tools/a12/` | v1.3.0: the equalities of cubindod, icoinico, dodindod and octinoct, the minimal edge a root of the polynomial of the paper (see [Added in v1.3.0](#added-in-v130)) |
| `PackLean/NS5L/` | v1.4.0: the 21 prism and antiprism cases of the second paper (see [Added in v1.4.0](#added-in-v140)) |
| `PackLean/D28/{CoreM.lean,MixCore.lean,IcoM,CubM}`, `PackLean/RD2/{TetMix,TetMixBox,MixFast,MixFastSound,MixPackSound}.lean`, `PackLean/Formal/{TetFarKM,TetFarKMCase}.lean`, `PackLean/Formal/Cases/{IcoTetM,CubTetM}.lean` | v1.5.0: the third proofs of icointet and cubintet, with mixed leaves (see [Added in v1.5.0](#added-in-v150)) |
| `SHA256SUMS_sources.txt`, `sources_vs_worktree.tsv` | SHA-256 of every file here, and its relation to the authors' working tree (see [Source identity](#source-identity)) |

## Build

Run in `lean/`. The times are those of the authors' machine (AMD Ryzen 7 5800X, 8 cores / 16 threads, 64 GB RAM, Windows 11).

Before the first build, install Lean with `elan` (the toolchain is pinned in `lean-toolchain`); on the first `lake build` Lake fetches the dependency Mathlib pinned in `lake-manifest.json`. For the formal proofs below, run `lake exe cache get` once first, or Mathlib itself is built from source. The Python packages of `requirements.txt` (`pip install -r requirements.txt` in the repository root) are needed only by the generators in `tools/` (for example the export scripts use SymPy); `build.py` itself uses the standard library only.

The targets in this block do **not** build the formal proofs of the 19 n = 2 cases; for those see [Formal proofs (v1.0)](#formal-proofs-v10) (`python build.py formal`).

```bash
# in: lean/
python build.py icoinoct     # about 40 s; cubinoct ~40 s, icoincub ~1 min, dodinico ~5 min, icointet ~4 min, cubintet ~12 min
python build.py all          # re-check of all n = 2 cases (not the formal proofs), then the #print axioms summaries
python build.py icoindod     # also octindod (~3 min), cubinico (~2 min), octintet (~5 min)
python build.py octinico     # ~3 min (mostly Data: the field Q(√2, √5)); tetintet ~16 min (the far sequence of 452,642 items)
python build.py tetintet_n05 # ~80 min (98 far modules, about 4,600 s; local about 75 s)
python build.py dodintet     # ~75 min one module at a time (the far R trees, 20 million characters)
python build.py dodincub     # ~2 min (far 62 s); dodinoct ~5 min (11 far chunks, far 129 s)
python build.py plateau      # n = 2..5 in a tetrahedron, decide +kernel (under 1 min)
python build.py inject       # injected-error certificates of D16, D28, D30, D31, D30S3, D40, D30X, D37N05, D45DT: each must fail with native_decide evaluating to false
python build.py inject d30s3 # only octinico (18 targets, about 2-3 min each); `inject d40` only tetintet (19 targets)
python build.py inject d30x  # dodincub and dodinoct (9 targets each that must fail, 2 each in EXPECT_PASS; ~16 min)
python build.py inject plateau   # the 24 plateau injected errors: each must fail ('decide' proved false, or a type mismatch)
python build.py kernel       # optional kernel trials (several minutes)
python build.py cubindod     # v1.0.0 enclosures; also icoinico, dodindod, octinoct (far 168-1,016 s each)
python build.py inject d44   # the injected errors of the four enclosures: 27 targets must fail, 1 in EXPECT_PASS builds
python build.py d87          # v1.0.0 upper bounds of octincub_n09 and dodinico_n13 (decide +kernel)
```

`build.py` calls `lake build <module>` for one module at a time, in dependency order. `lake build` alone builds only the shared checkers (`PackLean.lean`).

## Re-exporting the data

From the repository root (the exporters read `verifier/` and `certificates/` and change nothing there):

```bash
# in: repository root
python -X utf8 lean/tools/export_d16.py --prob icoinoct     # also dodinico, icoincub, cubinoct
python -X utf8 lean/tools/export_d28.py --prob icointet     # also cubintet
python -X utf8 lean/tools/export_d16e.py --prob octindod    # also icoindod
python -X utf8 lean/tools/export_d30.py
python -X utf8 lean/tools/export_d31.py
python -X utf8 lean/tools/export_d30s3.py
python -X utf8 lean/tools/export_d40.py                    # --kernel for Kernel/, --inject <kind> for Test/<Kind>/
python -X utf8 lean/tools/export_d37n05.py                 # --inject <kind> for Test/<Kind>/
python -X utf8 lean/tools/export_d45dt.py                  # --inject <kind> for Test/<Kind>/ (13 kinds)
python -X utf8 lean/tools/export_d30x.py dodincub          # also dodinoct
python -X utf8 lean/tools/export_d44.py cubindod           # also icoinico, dodindod, octinoct (v1.0.0)
python -X utf8 lean/tools/export_plateau.py --inject && python -X utf8 lean/tools/export_plateau.py --inject --n5
```

For the local stages that store no box tree, the exporters re-run the same search as the Python local checker and record the tree; the stored local records of cubinico, octintet, octinico and tetintet are exported as they are.
The injected-error variants of octinico are written with `export_d30s3.py --inject <kind> --out lean/PackLean/D30S3/Test/<Kind> --modprefix PackLean.D30S3.Test.<Kind>`; the variant `nolift` also needs the faulty record `d30_s3_octinico_local_faultnolift.json` (made by the Python local checker with `--fault nolift`), which is not among the certificates.

- **dodintet** (`PackLean/D45DT/`). Field Q(√5), using the D28 field elements and polynomials. The far part rebuilds the n tree (root [0,1]², 5,477 pair boxes, 114 outside boxes) and, for each pair box, the U and L trees from strings; Lean builds κ of each tree from k̂, the pair type and the offset, checks the pair sum at the corners, accepted leaves by the D28-style integer bound (√5 bracketed at 2^-120), discarded leaves by tr(RK) − tr(R) > 0 with the 60 piece rotations, L leaves by the point box lying in the tube parallelogram, offset ≤ 0, and the 8 corners of the R box in the cone |w_i| ≤ r0·w0 (w = q̄_c ⊗ q, exact in Q(√5)). The local part builds |q|²(F_c − κ) for every candidate of the two tubes from the tube constants, splits it into e₀ and Λ_c itself, and checks e₀ ≥ 0 at both ends of u and the lower bound of Λ_c > 0 on every leaf. The constants checks cover the piece, the rotations, the tube weights, the upper-bound placement and the sandwich 0 < 2√2(u_up − c̄) < 4·10^-10.

The D30X exporter (`tools/export_d30x.py dodincub|dodinoct`) imports `verifier/d30x_problems.py` and cross-checks the constants
written to Lean against the records: the strings S* and R* of the local record equal the problem built by `load_x` and
the claim record, and the integers written to `Data.lean` decode back to S*, to R* applied to the standard dodecahedron
(20 vertices) and to R* applied to the face normal n0, parsed independently from the record strings (review FD_d30x H4 (3)).
Injected errors: `--inject <kind> --out lean/PackLean/D30X/<Cub|Oct>/Test/<Kind> --modprefix PackLean.D30X.<Cub|Oct>.Test.<Kind>`;
only the parts that carry the error are kept in `Test/<Kind>/`.


What Lean builds for octinico and tetintet:

- **octinico** (`PackLean/D30S3/`). The far part walks the 4 chart trees of the stored far record with the D16 acceptance and discarding checks; an L leaf passes only if the 8 corners of its box lie inside the tube (exact integer test on the tube coordinates). The local part builds, on each of the 4 tube edges, the substitution p = τ(a1)·n + ρ·θ(a2) itself, checks the degree-0 identities (F divisible by ρ for all 36 candidates on the 4 edges, F(t·n) ≡ 0), and checks each leaf: single candidates (G = F/ρ > 0, conditions on A_j), and weighted + lifted leaves with the same formula as `d30_local.check_mix`, where Lean builds the lifting loss 2(n_f·Rq v − S*N) from the normals, vertices and S* (no Python values are copied). The constants include the tube basis, R* = spin(−1/5) applied by Lean to the unrotated octahedron, S* = C0·s* = √2 and s* = 3√2 − √10. The theorems state the Python counts on their right-hand sides (far 676 / 206 / 44, local 4·4·4·4 with 10 single and 6 weighted).
- **tetintet** (`PackLean/D40/`). Integers only. The far part rebuilds the n tree (root [0,1]², 236 ok boxes and 18 out boxes) and, for each n box and each side A / B, the R tree; an accepted leaf is checked by building the candidate expression |q|²·(G̃_c,μ ∓ κ_N) from the definition of G̃ at the corners of the n box (types F, M(μ) and S), a discarded leaf by tr(Rk) − tr(R) > 0, an L leaf by the n box lying in N₁ and the 8 vertices of the R box lying in the cube of its centre. The local part builds P_c from each of the 7 centres, splits it into e₀ and Λ_c itself, and checks e₀ ≥ 0 and the lower bound of Λ_c > 0 on every leaf. The constants checks cover the piece rotations, the centres as images of R̂, the κ coefficients, the upper-bound placement and the bracketing s̄ < s_up < s̄ + 10⁻⁹.

Some injected-error variants are expected to **build**, because they move a constant in the easy direction for that module (`build.py` lists them as `EXPECT_PASS`): `D30.Test.RhoBig.Far` and `.Consts` (a larger local region only makes the far region easier; the local module rejects it) and `D31.Test.UJ.LocJ` (a narrower band $J$ only makes the local lemma easier; the far module rejects it). In v0.3.0: `D30S3.Test.RhoBig.Far` / `.Consts` and `D30S3.Test.TwBig.Far` / `.Consts` (a wider tube keeps the leaves of the original tube inside it, so the far check only gets easier, and the widened constants are consistent with each other; the local modules reject both), `D30S3.Test.TcShift.Consts` (the tube centre is not a checked constant; the local and far modules reject the shift), and `D40.Test.R0Big.Far000` (a larger r₀ keeps the 1/32 L leaves inside the larger region; the local modules LocS and LocC reject it).
Each `D30S3/Test/<Kind>/` directory holds every exported part, but only the parts that carry the injected error are targets (`INJECT_ONLY` in `build.py`); the untouched parts are not built.

Kernel trials (`build.py kernel`, not part of `all`): for octinico, the first 40 far items, 3 tube leaves, one candidate and one local leaf (about 50 s and 3.4 GB in the original run; one whole tube edge exceeded 10 GB and was stopped); for tetintet, all constants theorems, three small n boxes (about 400 s and 7.1 GB) and three local faces (the middle n box exceeded 8 GB and was stopped). Their `#print axioms` show only the three standard axioms. The full certificates use `native_decide`.


## Formal proofs (v1.0)

`PackLean/Formal/Cases/DodTet.lean` (the case `dodintet`) imports 258 generated modules of `PackLean/E3i/{Gen,Bun,NT}/` (223 MB) that are not stored here, so they must be written before the formal proofs can be built. The steps, in order (details of steps 3–5 in [tools/e3i/README.md](tools/e3i/README.md)). The `bash` blocks use POSIX shell syntax (`cp`, `grep`, `sha256sum`); on Windows run them in a POSIX shell such as Git Bash, not in PowerShell or cmd.

1. **Environment.** [elan](https://github.com/leanprover/elan) (it installs the toolchain pinned in `lean-toolchain`, `leanprover/lean4:v4.36.0-rc2`, on the first `lake` call); Python 3.10 or later with the packages of `../requirements.txt` (`numpy` is needed by step 4). The authors' machine had 64 GB of RAM and a 16 GB page file; with less memory, lower `--jobs` in step 4, for example `python -X utf8 lean/tools/e3i/rebuild.py --jobs 2` (the default is 4; one module can take about 8 GB of commit memory).
2. **Mathlib cache** (once; downloads the compiled Mathlib of the commit in `lake-manifest.json`):

   ```bash
   # in: lean/
   lake exe cache get
   ```

3. **Put the Python far checker where `coarsen.py` expects it.** `tools/e3i/coarsen.py` imports `d45_dodintet_far.py` from `pp/global_opt/` next to `lean/` (its place in the authors' working tree); in this repository the same checker is in `verifier/`:

   ```bash
   # in: repository root
   mkdir -p pp && cp -r verifier pp/global_opt
   cp certificates/d45_dodintet_upper.json certificates/d45_dodintet_far.json certificates/dodintet_n02.json pp/global_opt/
   ```

4. **Write and build the 258 modules** (about 9.5 hours on 8 cores in the authors' run, up to about 30 GB of commit memory; `--dry-run` lists the stages without running them):

   ```bash
   # in: repository root
   python -X utf8 lean/tools/e3i/rebuild.py
   ```

   `rebuild.py` compares the 101 written `Gen/` files with the SHA-256 list `tools/e3i/export_meta_kernel.json` and stops at the first difference. It ends with exit code 0 only after `DodTet` is built and its three checked theorems (listed in `tools/e3i/README.md`) depend on the three standard axioms only; on any failure it stops with exit code 1.
5. **Check the other 159 generated files** (`Bun/`, `NT/`; `rebuild.py` does not check them). No output means that all files match:

   ```bash
   # in: lean/
   grep -v '^#' tools/e3i/sha256_bun_nt.txt | sha256sum -c --quiet
   ```

6. **Build the formal proofs** (the 19 case modules one at a time, then `PackLean.Formal.N2All`; one target at a time the peak memory was 15.6–26.3 GB, the per-target times in `build_log.txt` are 35–292 s):

   ```bash
   # in: lean/
   python build.py formal
   ```

   With 16 GB of memory the far segment theorems of the D44 cases (cubindod, icoinico, dodindod, octinoct; up to about 22 GB each at the end of dodindod) swap. The journal's review of the paper (platonic-packing#150) proved the same segment theorems in another way: each segment is evaluated only inside the one or two chunks of the token list that hold it. This fits in 16 GB (`review/150/lean/SegChunk.lean` in the platonic-packing repository). It is a different proof of the same statements; the proofs stored here are unchanged.

7. **Read the result.** Success is: every one of the 20 targets (the 19 case modules and `N2All`; `Spec` is built as their dependency. The recorded build of `build_log.txt` also ran `Spec` as a target of its own, so it speaks of 21 targets) prints `passed`, the last line is `== 20/20 as expected, … s total`, the exit code is 0, and every axiom line printed under a target lists only `propext`, `Classical.choice`, `Quot.sound`: either `… depends on axioms: [propext, Classical.choice, Quot.sound]` (`#print axioms`) or `axiom audit: … theorem(s) use only propext, Classical.choice, Quot.sound` (`#assert_std_axioms`). In particular `Lean.ofReduceBool` (`native_decide`) and `sorryAx` must not appear. A target that fails prints `FAILED` and its error lines, and the exit code is 1. `#assert_std_axioms` (`PackLean/AxiomAudit.lean`) also makes a target fail by itself when one of the 19 main theorems or `n2_all` uses another axiom.

| claim (Spec.lean) | main theorem | module |
|---|---|---|
| cubinoct_n02 | `PackLean.Formal.Up.cubinoct_n02_proof` | `Formal/CubinoctUpper.lean` |
| icoincub_n02, dodinico_n02, icoinoct_n02, icoindod_n02, octindod_n02, cubinico_n02, icointet_n02, cubintet_n02, octintet_n02, octinico_n02, dodincub_n02, dodinoct_n02, tetintet_n02, dodintet_n02, cubindod_n02, icoinico_n02, dodindod_n02, octinoct_n02 | `PackLean.Formal.Cases.<Case>.<claim>_proof` | `Formal/Cases/{IcoCub,DodIco,IcoOct,IcoDod,OctDod,CubIco,IcoTet,CubTet,OctTet,OctIco,DodCub,DodOct,TetTet,DodTet,CubDodR,IcoIco,DodDod,OctOct}.lean` |
| all 19 | `PackLean.Formal.N2All.n2_all` | `Formal/N2All.lean` |

## Added in v1.1.0

v1.1.0 adds new files only. No `.lean` file of v1.0.0 changes, nor `lean-toolchain`, `lakefile.toml` or `lake-manifest.json` (so Mathlib is the same); under `lean/`, only this README, the two SHA-256 tables, `build.py` and `tools/check.py` are edited. The edits to `build.py` and `tools/check.py` only make a failure visible (an empty list of modules now fails, and the exit code of `lean` is checked); what is built is the same. `PackLean.lean` and `build.py` do not import or build the new files, so the builds above are unchanged. The new main theorems below depend only on `propext`, `Classical.choice`, `Quot.sound`: `A9q/Main.lean` and `P1k/*.lean` stop the build otherwise (`#assert_std_axioms`), `P1k/*.lean` also print them (`#print axioms`), and `rebuild_x.py` (A9q) and `python -X utf8 tools/check.py PackLean/Formal/Refl.lean --axioms PackLean.Formal.fitsRefl_iff_fits PackLean.Formal.isMinEdgeRefl_iff` print them.

| claim | main theorem | module | build (in `lean/` unless noted) |
|---|---|---|---|
| dodintet_n02_eq (`Formal/SpecEq.lean`): `IsMinEdge dod tet 2 dodintet_s0` | `PackLean.A9q.Main.dodintet_n02_eq_proof` | `A9q/Main.lean` | `python -X utf8 lean/tools/a9q/rebuild_x.py --jobs 3 --bun-jobs 1` in the repository root, after steps 1–3 of [Formal proofs (v1.0)](#formal-proofs-v10) |
| the far region of cubindod, icoinico, dodindod, octinoct at the equality target | `PackLean.P1k.{CubDodEq,IcoIcoEq,DodDodEq,OctOctEq}.far_eq` | `P1k/*.lean` | `lake build PackLean.P1k.CubDodEq` (and the other three) |
| reflections allowed or not, the same values | `PackLean.Formal.fitsRefl_iff_fits`, `PackLean.Formal.isMinEdgeRefl_iff` | `Formal/Refl.lean` | `lake build PackLean.Formal.Refl` |

**The dodintet equality (`PackLean/A9q/`).** `dodintet_s0` is a number in nested square roots, written out in `Formal/SpecEq.lean`, which imports `Formal/Spec.lean` and does not change it. That this number is the root s₀ of the polynomial P of the paper is proved in Lean since v1.2.0 ([Added in v1.2.0](#added-in-v120)). The proof reuses, unchanged, the v1.0 dodintet modules `E3i/Coarse/`, `E3i/Bun/Recs.lean` and `E3i/NT/NTree.lean`; the first stage of `rebuild_x.py` writes these with `tools/e3i/rebuild.py` if they are not there (so step 3 above is needed). 330 modules are generated and not stored (`A9q/GenX/` 101, `A9q/BunX/` 153, `A9q/LocalXK/` 76); `rebuild_x.py` writes them, compares them with `tools/a9q/sha256_a9q.txt` (it stops at the first difference), builds `PackLean.A9q.Main` and prints the axioms of its three checked theorems. The stages, the module order and the generated files are described in [tools/a9q/README.md](tools/a9q/README.md). On the authors' machine one `GenX` module took about 11 minutes with a peak of 3.0 GB, one `BunX/F*` module about 1 minute with a peak of 9–10 GB (three at a time exceeded 28 GB), and loading `Main` about 11 GB; with 16 GB of memory keep `--bun-jobs 1`. The whole run, on top of the v1.0.0 build, took 7.8 hours of wall-clock time with `--jobs 3 --bun-jobs 1` (about 20 CPU hours, most of it in `GenX`). `KData.lean` and `LocalXData.lean` are stored; their generators `tools/a9q/export_kdata.py` and `export_local_x.py` are included as they were run, and read the Python modules `d45x_dodintet_common.py` and `d45x_dodintet_local.py` (in `verifier/` here) from `pp/global_opt/`, as in step 3.

**The far region at the equality target (`PackLean/P1k/`).** For the four cases with a symmetric container, `far_eq` states: if the linear programme of the pair is feasible at `(R, t, S)`, then it is feasible at the same `S` for some rotation `Q`, and `S̄ ≤ S` or the chart-0 point of `Q` lies in the cube of half-width `ρ₀` (the constants are in the docstring of each theorem). It is checked from a second far certificate with another leaf rule (rule Ca, `PackLean/RD2/Ca*.lean`: the multipliers of a leaf are affine in the box coordinates). The modules are generated and stored (each carries a header comment; the generator is not part of this repository). In the authors' build the 123 modules took 6,614 s one at a time, and the peak was 16.4 GB with two builds at a time. This does not bring the four equalities into Lean: `S̄ > C₀s₀`, the local region and the upper bound are checked in Python (paper, §6.7). (Since v1.3.0 these three parts are in Lean as well; see [Added in v1.3.0](#added-in-v130).)

**Reflections (`Formal/Refl.lean`).** It imports only `Formal/Spec.lean`. For each of the five solids, every container, every `n` and every `s`, `FitsRefl K C n s ↔ Fits K C n s`, hence `IsMinEdgeRefl K C n s ↔ IsMinEdge K C n s`.

## Added in v1.2.0

v1.2.0 adds new files only. No `.lean` file of v1.1.1 changes, nor `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`; under `lean/`, only this README, the two SHA-256 tables and `build.py` (two new targets, `tets` and `sc1`) are edited. `PackLean.lean`, `N2All` and `build.py formal` do not import or build the new files, so the builds above are unchanged. The new main theorems below depend only on `propext`, `Classical.choice`, `Quot.sound`.

| claim | main theorem | module | build (in `lean/` unless noted) |
|---|---|---|---|
| dodintet equality, s₀ the root of P | `PackLean.A9q.RootPMain.dodintet_n02_eq_root`, `…_eq_unique` | `A9q/RootPMain.lean` | `lake build PackLean.A9q.RootPMain`, after `PackLean.A9q.Main` (see [Added in v1.1.0](#added-in-v110)) |
| tetintet equality, s₀ the root of P | `PackLean.A15.tetintet_n02_eq_one`, `PackLean.A15.tetintet_n02_eq` | `A15/Main.lean` | `python -X utf8 lean/tools/a15/rebuild.py` in the repository root |
| icointet_n02 (second proof) | `PackLean.Formal.Cases.IcoTetS.icointet_n02_proof` | `Formal/Cases/IcoTetS.lean` | `python build.py tets` |
| cubintet_n02 (second proof) | `PackLean.Formal.Cases.CubTetS.cubintet_n02_proof` | `Formal/Cases/CubTetS.lean` | `python build.py tets` |
| the five vertex sets of `Spec.lean` (count, minimal distance 1, number of points at distance 1, norm, centroid, nonempty interior; 7 theorems each, 35 in all) | `PackLean.Formal.SpecSound.{tetV,cubeV,octV,icoV,dodV}_{eq,ncard,min_dist,nbr,norm,centroid}` and `{tet,cube,oct,ico,dod}_interior` | `Formal/SpecSound.lean` (imports only `Formal/Spec.lean`; no other module imports it) | `lake build PackLean.Formal.SpecSound` |
| cubindod, icoinico, dodindod, octinoct (second proof, chunked far segments) | `PackLean.Formal.Cases.{CubDodRC,IcoIcoC,DodDodC,OctOctC}.<case>_n02_proof`, `sc1_<case>` | `Formal/Cases/*C.lean`, `SC1/` | `python build.py sc1` |

### The five vertex sets (`Formal/SpecSound.lean`)

For each of `tetV`, `cubeV`, `octV`, `icoV`, `dodV` of `Spec.lean` it checks: the set is the image of an explicit finite table of points (coordinates `c·(a + bφ)` with integers `a`, `b`); the number of points (4, 8, 6, 12, 20); two different points are at distance at least 1; every point has exactly 3, 3, 4, 5, 3 points at distance exactly 1; all points have the same norm (the circumscribed sphere is centred at the origin); the sum of the points is 0; the convex hull has nonempty interior. The distance checks are integer checks decided by `decide +kernel`. That the faces of the convex hull are regular polygons, and that the pairs at distance 1 are exactly the edges of the convex hull, is not checked in Lean. The file contains no `sorry` and no `native_decide`; `#print axioms` of the 35 theorems lists only `propext`, `Classical.choice`, `Quot.sound`. The file was checked on its own in the authors' working tree with `lean/tools/check.py` (no errors, no `sorry`, no warnings; 58 s on 2026-12-09) and `lake build PackLean.Formal.SpecSound`; its only import, `Formal/Spec.lean`, is byte-identical to the one here, and the file here is byte-identical to the checked one. It was also built on 2026-12-09 in a fresh copy holding only `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `PackLean/Formal/Spec.lean` and `PackLean/Formal/SpecSound.lean` (byte-identical to the files here), with a freshly downloaded Mathlib cache (Lean 4.36.0-rc2, Mathlib `9d581dff…`): `lake build PackLean.Formal.SpecSound` succeeded in 163 s, and `#print axioms` of all 90 theorems of the file lists only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`). This covers `SpecSound.lean` and its imports only, not a build of the whole bundle. No theorem of the nineteen results depends on it.

### The dodintet equality for the root of P

`A9q/RootP.lean` is written by `tools/a9q/export_rootp.py` from the keys `0a/s0_minpoly`, `0a/w_minpoly` of `certificates/d45_dodintet_step0.json` and is stored (the script rewrites it byte for byte; needs SymPy). It proves `P_s0` (`P(s√) = 0`, from `P_w(4c₀) = 0` decided exactly in the tower `ℤ[φ][√c₁][√c₃]` with `P(s) = P_w(√2 s)·P_w(−√2 s)` and `√2·s√ = 4c₀`), `s0_mem` (`8.4777 < s√ < 8.4778`), `P_strictMonoOn` (`P′ > 0` on the interval, from the Taylor coefficients of `P′` at 8.4777) and `root_unique`. On top of a build of `A9q.Main`, `RootP` took about 30 s and `RootPMain` about 40 s on the authors' machine (2026-12-01); `#print axioms` of the two theorems on 2026-12-04 printed the standard three. `A9q/RootP.lean` was written on 2026-12-01 and added to the bundle on 2026-12-04. Both files were built in the authors' working tree, not in a copy of this bundle (the two files are byte-identical to the ones built there, compared on 2026-12-09); the 330 modules of `A9q.Main` that they build on were not built in a copy either. `P` of `PackLean.A9q.RootP.P` is defined in `A9q/RootP.lean` from the key `0a/s0_minpoly`; the polynomial `tetintetP` of the tetrahedron case is in the claim file `Formal/SpecEqTet.lean`.

### The tetintet equality

`rebuild.py` builds the 245 modules of `A15/K/` one at a time and then `PackLean.A15.Main`. On the authors' machine the modules of `A15/K/` took 19.2 hours in sum in the first build and 14.8 hours in the build described below. Memory: when every module is built by its own `lake build` call, as in that build, the process tree peaked at about 10.2 GB; a single `lake build` that builds `K/LocData` together with `Pre` and `LocGlue` peaked at 17.8 GB in the first build, so allow about 18 GB for the last stage of `rebuild.py` and do not run it beside other heavy jobs.

A build in a copy of this bundle (2026-12-07 and 12-08; Mathlib taken already built from the working tree): the 245 modules of `A15/K/items.txt` each exit with 0 (in three runs, because a time limit stopped the wrapper twice), then the 44 imported and 25 other modules, one `lake build` each, and `rebuild.py` with no arguments with all stages passing; the axiom reports of `tetintet_n02_eq`, `tetintet_n02_eq_one`, `K.far_hb` and `K.hlocA` list only the three standard axioms. The log is `build_log_a15.txt`. The bundle was changed after this build only in comments of `tools/a15/rebuild.py`, the READMEs, `build.py` and in the files of the chunked route added (no `.lean` file of `A15`, `D28` or `Formal` that was built changed).

The 250 generated files (`A15/ConstsData.lean`, `A15/UpperData.lean`, `A15/K/`) are stored. `tools/a15/rebuild.py --check-sha` compares them and the two certificate files they are written from with `tools/a15/sha256_a15.txt`; `--only export` writes them again into a scratch directory and compares them (about half a minute). Details: `tools/a15/README.md`.

### Second proofs of icointet and cubintet

**Coarser far trees.** The far part of the two tetrahedron cases covers the cut-plane normals `n` by a tree of boxes and, inside each box of `n` (a "pair" in the modules), the rotations `R` by a tree of boxes. In v1.0 every box of `n` wider than 1/16 is split before its leaf test is tried. The new far records (`d28_icointet_far_w4`, `d28_cubintet_far_w4`, made by `verifier/d28_far.py run --forced 2` and replayed by `tests/replay_all.py icointet_w4 cubintet_w4`; re-created with the code of this version, the decompressed box records are identical byte for byte) split only down to 1/4 and then go on exactly as before: the same leaf test, the same rule for discarding a box, the same choice of the multipliers. Fewer boxes of `n` are needed, and each needs fewer leaves.

**Shared D leaves (`D28/CoreS.lean`, `Formal/TetFarKDS.lean`).** A D leaf (a box of `R` discarded because a rotation `m` of the piece raises the trace on the whole box) is checked by `discLb P b m > 0`, which reads neither the box of `n` nor the local flag. So the distinct pairs `(b, m)` of all D leaves of a case are collected in one table `dtab` (`D28/{Ico,Cub}S/K/DTab.lean`: 198 rows for icointet, 397 for cubintet), the table is checked once (`dtab_ok : dTabOk P dtab = true`, `K/DTabOk.lean`, in parts joined by `dTabOk_append`), and the segment check `wsegOkS` accepts a D leaf when `(b, m)` is in the table. `wstepS` differs from the step `wstep` of v1.0 only at the D leaf; `TetFarKDS.wseg_ofS` turns `dTabOk P tab = true` and `wsegOkS … = true` into the segment statement `WSeg` of v1.0, and from there the far theorem `pairOk P p = true` of each pair is proved as in v1.0 (`rtree_of`, `pairOk_of`, `far_cert` unchanged).

| case | boxes of `n` | leaves | D rows in the table | far modules | CPU time of the far modules |
|---|---|---|---|---|---|
| icointet, v1.0 (1/16) | 324 | 57,352 | – | 262 | 19,953 s |
| icointet, v1.2.0 (1/4, shared D) | 100 | 21,091 | 198 | 212 | 8,506 s (0.43) |
| cubintet, v1.0 (1/16) | 316 | 135,358 | – | 629 | 70,057 s |
| cubintet, v1.2.0 (1/4, shared D) | 120 | 63,891 | 397 | 617 | 40,576 s (0.58) |

The times are sums over the modules, one module at a time, on the authors' machine; the builds were made on different days under different loads (the cubintet build of v1.2.0 ran beside a six-process job), so the ratios may move by more than a tenth. Measured side by side in the same hour on the first pairs, the table alone took 0.86 times the time of the same segments without it (icointet 812 s against 944 s, cubintet 1,273 s against 1,473 s). The largest module is `K/DTabOk` (2.65 GB for icointet, 2.85 GB for cubintet); the pair modules peaked at 2.0–2.3 GB.

**How the new far region is joined.** `Formal/Cases/IcoTetS.lean` and `CubTetS.lean` are written by `tools/export_tet_cases.py --kernel --far S` (working tree) from the same template as `IcoTet.lean` and `CubTet.lean`. They import the constants, the local regions and the upper bound of v1.0 (`D28/{Ico,Cub}/K/Consts`, `K/Local`, `Upper`) unchanged and only the far region from `D28/{Ico,Cub}S/K/Far`. The data `D28/{Ico,Cub}S/Data.lean` is that of `D28/{Ico,Cub}/Data.lean` with another namespace; the theorem `hPW : PackLean.D28.IcoS.P = PackLean.D28.Ico.P := rfl` (and the same for `CubS`) moves the far theorems to the constants of v1.0, and `TetCase.tet_case` then puts the parts together as before. The checkers of v1.0 (`D28/Core.lean`, `D28/FarSeg.lean`, `Formal/TetFarKD.lean`) are used unchanged; every module of the new far region uses `decide +kernel` only (no `native_decide`, no `sorry`, no new axiom). The exporters in `tools/` of this bundle are those of v1.0 and do not write the new modules (the options `--dtab` and `--far S` exist only in the authors' working tree); the stored `.lean` files are what Lean checks.

**Build.** A copy of this bundle was also built with `python build.py tets` (2026-12-07): 833 of 833 modules passed, exit code 0, and both main theorems report the three standard axioms only; Mathlib was taken already built from the working tree, and the 6,046 files then listed in `SHA256SUMS_sources.txt` were the same in the copy. That build was interrupted twice by a time limit and continued (115 imported modules 5,812 s, then the 833 modules in about 11.6 hours of wall time); the lines of those runs were not stored, so `build_log_tets.txt` holds the complete output of a further run in which every module was already built (its times, 3–10 s, are up-to-date checks, not build times). In the authors' run (2026-12-06, `lake build` of one case module at a time, with the far modules already built) the case module took 46 s (`IcoTetS`) and 35 s (`CubTetS`); in `build_log.txt` of v1.0 `IcoTet` and `CubTet` took 200 s and 35 s. The axiom report of each lists only `propext`, `Classical.choice`, `Quot.sound` (`#assert_std_axioms` stops the build otherwise). The bundle's copies of the 948 modules these two import were compared with the authors' working tree: 109 byte for byte, 839 the same after removing comments (the comments of the 834 new files were translated into English).

### The chunked far segments of cubindod, icoinico, dodindod, octinoct

The route comes from the review of the submission made for the editor, Alejandro Zarzuelo Urdiales; the review states that it was prepared by Claude (Anthropic) working for the editor (platonic-packing#150, `review/150/lean/SegChunk.lean` and `review/150/lean150.py`, commit 8c8fa9c, retrieved 2026-12-02). Each of the 9,984 segment theorems is evaluated inside the one or two chunks of 3,000 tokens that hold it. 1,022 files are new: `Review150/SegChunk.lean` (the review's, unchanged), the 4 chunk modules `Review150/Chunks/<case>.lean` and the 668 part files `D44/*/KR/Far*_q*.lean` (generated by the review's script `lean150.py split`, run unchanged on the v1.0.0 sources, with the carriage returns that Windows added removed), and 349 files of ours (336 chains `KC/FarNN.lean`, 4 `KC/Far.lean`, 4 case files `Formal/Cases/*C.lean`, 5 files in `SC1/`). The part files and the chains keep the header and other comments of the v1.0.0 sources, partly in Japanese; in particular the first line of a part file names the exporter of v1.0.0, not the review's script.

**Memory.** A part file needs about 4.7 GB at most, instead of about 22 GB for the v1.0.0 far modules. The last far module of each case, `KC/Far.lean`, still handles the whole token list: for dodindod it took 127 s with a peak of 18.5 GB on the authors' Windows machine (14.4 GB or less for the other three cases), while the module of the same form in the review build (`KR.Far`) compiled in 715 s with a peak of 15.1 GB on a 16 GB runner. We therefore do not claim that the whole build fits in 16 GB. The case files peak at 10.4–12.5 GB. `python build.py sc1` builds one module at a time. The target `sc1` itself has not been run by the authors; their build went through the same 1,021 modules with another driver.

**Agreement with the review's build.** For 96 of the 673 files taken from the review (`SegChunk` was written for the review, and 672 files were made by `lean150.py split`; of the 96: `SegChunk`, all 4 chunk modules, 91 part files) we compiled the file directly with `lean`, and the resulting `.olean` has the SHA-256 listed in the review's `lean_results/modules.tsv`; none differs. This is strong evidence that these files have the same content as the ones compiled in the review; it is not a check of correctness, it covers these files only (28 part files of icoinico have no value in that table), and the `.olean` files compared are not the ones produced by `lake build`.

**Where it was built.** Correctness rests on the authors' `lake build` and on `#print axioms`, which reports only `propext`, `Classical.choice`, `Quot.sound` for the eight theorems. That build was run in the authors' working tree, not in a copy of this bundle. The 1,022 new files are byte-identical to the files built there. Of the 364 other modules of the project that `PackLean.SC1.Check` imports (directly or indirectly), 78 are byte-identical, 279 differ in line ends only and 7 in comments and line ends only; none differs in code. Every line of the `SHA256SUMS_sources.txt` of the tag v1.0.0 holds for this directory except those of this README, `build.py` and `tools/check.py`.

## Added in v1.3.0

v1.3.0 adds new files only. No `.lean` file of v1.2.0 changes, nor `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`; under `lean/`, only this README, the two SHA-256 tables and `build.py` (one new target, `eqs0`) are edited. `PackLean.lean`, `N2All` and the other targets of `build.py` do not import or build the new files, so the builds above are unchanged.

| claim | main theorem | module | build (in `lean/`) |
|---|---|---|---|
| cubindod, icoinico, dodindod, octinoct: the minimal edge lies in the enclosure of `Spec.lean` and is a root of the polynomial of the paper | `PackLean.Formal.Cases.EqS0.{cubindod,icoinico,dodindod,octinoct}_n02_eq_poly_proof` (claims `PackLean.Formal.<case>_n02_eq_poly`) | `Formal/Cases/EqS0.lean`; claims in `Formal/SpecEqS0.lean` | `python build.py eqs0` |

### The statements (`Formal/SpecEqS0.lean`)

The file imports only `Formal/Spec.lean` and does not change it (the same arrangement as `SpecEqTet.lean` for tetintet). For each of the four cases it defines the integer polynomial of Table 2 of the paper as the list of its coefficients from degree 0 (`cubindodF`, `icoinicoF`, `dodindodF`, `octinoctF`, of degrees 32, 48, 28, 20; the coefficients are those of `certificates/f6_cubindod_minpoly.json`, `f6_icoinico_poly.json`, `f6_dodindod_poly.json`, `f6_octinoct_poly.json`, compared on 2026-12-09; the comment of `cubindodF` says `f6_cubindod_poly`, the name of the same list in the authors' working tree), its value `polyVal` (Horner's form), and the claim

`<case>_n02_eq_poly : ∃ s : ℝ, a ≤ s ∧ s ≤ b ∧ polyVal <case>F s = 0 ∧ IsMinEdge K C 2 s`

with the two numbers `a`, `b` of `<case>_n02` in `Spec.lean` (the same enclosure as `EdgeBetween K C 2 a b`). Not stated: that this root is the only root of the polynomial in the interval of the paper (for these four that is not proved in Lean; it stays part of the computer-assisted claim, checked by `verifier/p1_table2.py`), the irreducibility of the polynomial, the case with reflections allowed, and the uniqueness of the optimal configuration.

### How the proofs are put together (`PackLean/A12/`)

`A12/Main.lean` (`isMinEdge_of_far_near`, case-independent) joins three parts into `IsMinEdge K C 2 s₀`: the far region at the equality target, proved in v1.1.0 (`P1k/<Case>Eq`, `RD2/CaFarOnlyL.far_onlyCL`: a feasible point of the LP has a representative that is either above the bound or in a small cube around the optimal rotation); the near region, new here (every feasible point with its rotation in that cube has value at least that of `s₀`); and the exact upper bound, new here (one feasible point of the LP at `s₀`, with exact arithmetic). The near region uses three forms of the same box test: `NearQx` for cubindod (first-order leaves), `NearS2` for octinoct and `NearS3` for dodindod and icoinico (first- and second-order leaves; the second-order leaves are the boxes where the gradients of the active constraints cancel, and use the rounded multipliers of the certificate as weights). The upper bound uses `UpK` (cubindod) and `UpL` (the other three), which evaluate the LP rows in the number field `K = ℚ(γ)` of a scaled value `γ = l·s₀` (and, where needed, in a quadratic extension `L = K[√D]`) with signs decided from rational enclosures.

Per case, `A12/Test/<Case>S0.lean` states the result for `γ` and the monic polynomial `Pf` of `γ`. For dodindod, icoinico and octinoct, `A12/Test/<Case>Paper.lean` (written by `tools/a12/gen_paper_bridge.py`) moves it back to `s = γ / l` and the polynomial of the paper (`<case>_s0_paper`), and then to the two numbers of `Spec.lean` (`<case>_s0_dec`); for cubindod `Pf` is the polynomial of the paper itself (`l = 1`), and `EqS0` uses `CubDodS0.cubindod_s0` directly. `Formal/Cases/EqS0.lean` (written by `tools/a12/gen_spec_eq_s0.py`) only checks that `polyVal` is the evaluation used in `A12` and that the coefficient lists are equal (`decide +kernel`).

Every module uses `decide +kernel` and ordinary proofs only (no `native_decide`, no `sorry`, no new axiom). `#assert_std_axioms` (which stops the build otherwise) is applied to the main theorems of the hand-written modules (among them `A12.Main.isMinEdge_of_far_near`, `<Case>S0.<case>_s0`, `<case>_s0_paper`, `<case>_s0_dec`) and to the four theorems of `EqS0`, so their axioms are only `propext`, `Classical.choice`, `Quot.sound`.

### Files

422 new `.lean` files: 47 written by hand (the 27 new files `A12/*.lean`, and 20 files of `A12/Test/`, per case `<Case>Main`, `<Case>S0`, `<Case>Up` and the joining modules of the near region and of the `K` side) and 375 generated by the 14 scripts `tools/a12/gen_*.py` (each generated file names its script in its first line). The scripts are included for reference: they read records and intermediate files of the authors' working tree that are not in this bundle, so they cannot be re-run from here (`gen_kz_cubdod.py` also needs Python 3.12 or later, for its nested f-strings); the stored `.lean` files are what Lean checks. Of the 934 modules of the project in the import closure of `Formal.Cases.EqS0`, the other 512 were already in the bundle; they differ from the working tree in comments only (checked on 2026-12-09). In the new files, four comment lines were translated into English and the opening comments of five files were corrected (the record of reviews in `A12/UpL.lean`, `LExt.lean`, `Main.lean`; the notation of the denominators in `A12/Test/DodDodNearS.lean`, `IcoIcoNearS.lean` and in their two generators); the code is that of the working tree. Other hand-written files of `A12/` still say “no third-party review” in their opening comment, as written before the reviews; the reviews are listed in [review_log.md](../docs/review_log.md#v130).

Comments of earlier files that v1.3.0 does not change: the opening comment of `RD2/CaFarOnlyL.lean` (the local cube is checked outside Lean) describes v1.1.0; the local cube is in Lean since v1.3.0. In `RD2/CaSound.lean` the names `caQ_gEval` and `caSum_geom` of the opening comment refer to `caQ_spec` and `ca_value` (`rawC_sum`). The field `sstar` of `P1k/*Eq/PEq.lean` holds the rational target S̄ of the far region, not s*.

### Build

`python build.py eqs0` builds the 424 modules of `A12/`, `Formal/SpecEqS0.lean` and `Formal/Cases/EqS0.lean` one at a time in import order; their other imports (the far modules of `P1k/` and of `D44/Icoinico/KR/`, `D44/Dodindod/KR/` of v1.0.0, and Mathlib) are built by Lake when first needed. In the authors' working tree the new modules were built one module at a time between 2026-12-06 and 2026-12-09; in the logs kept (333 of the 422 modules) the largest peak was 13.9 GB and the longest time 1,177 s (both `A12/Test/DodDodUpZ`). The last five modules (`Formal.SpecEqS0`, the three `…Paper` modules and `Formal.Cases.EqS0`) were built on 2026-12-09 in 45–143 s each with a peak of 7.9–10.0 GB. The whole closure was then built in a copy of this bundle (lean/ copied without `.lake`, Mathlib `9d581dff…` with Lean 4.36.0-rc2 from the cache), by `lake build <module>` for each module rather than by `build.py`: all 934 modules of `PackLean` (Mathlib not counted) that `Formal.Cases.EqS0` imports (the 422 new modules of `A12/` and `Formal/`, the far modules of `P1k/`, `D44/Icoinico/KR/` and `D44/Dodindod/KR/`, and the rest of the v1.0.0 to v1.2.0 modules they need) were built, in import order, from 2026-12-09 to 2026-12-13, with no failure. The first 47 modules were built one at a time and the rest two or three at a time (the run was stopped and restarted five times; a module already built was not built again). The sum of the module times is about 652,000 s (about 181 hours of CPU time, not the wall-clock time of the build). The longest module was `Dodindod.KR.Far109` (5,170 s); the largest memory peak of one module was that of `Dodindod.KR.Far117` (22.5 GB). So building one far module of `Dodindod` needs about 24 GB of memory, and building several at a time needs that much for each. The four theorems `cubindod_n02_eq_poly_proof`, `icoinico_n02_eq_poly_proof`, `dodindod_n02_eq_poly_proof` and `octinoct_n02_eq_poly_proof` of `Formal/Cases/EqS0.lean`, and `far_eq` of the four `P1k/*Eq` modules, print `depends on axioms: [propext, Classical.choice, Quot.sound]` in that build. The log, one line per module with its time and peak memory and the axiom lines at the end, is [`build_log_eqs0.txt`](build_log_eqs0.txt).

## Added in v1.4.0

v1.4.0 adds the Lean files of the second paper, *Two prisms or antiprisms in a cube: the open cases of the centre argument, and twelve more*. It adds new files only: no `.lean` file of v1.3.1 changes, nor `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`. The targets of `build.py` do not import or build the new files.

### The 21 cases

Every claim has the form `IsMinEdge K cube n s` of `Formal/Spec.lean`: `s` is the least `s ≥ 0` such that `n` copies of `K`, moved by rotations and translations, lie in the cube of edge `s` with pairwise disjoint interiors. Each also has a theorem `…_refl` in which reflections are allowed. Uniqueness of the configuration is not claimed.

`prism m L` is the prism of height `L` over the regular `m`-gon of side 1; `antiprism m` is the regular antiprism with all edges 1, of height `antiH m`; `circR m` is the circumradius `1/(2 sin(π/m))`. They are defined in `NS5L/Spec.lean` as intersections of half-spaces; `NS5L/HullEq.lean` proves that they are the convex hulls of their vertices.

| case | claim, file in `NS5L/` | `K` | `n` | minimal edge | main theorem |
|---|---|---|---|---|---|
| pr5incub_n02 | `Spec` | `prism 5 1` | 2 | 2 | `Pr5Main`: `pr5incub_n02_holds` |
| pr8l15incub_n02 | `Spec` | `prism 8 (3/2)` | 2 | 3 | `Pr8l15Main`: `pr8l15incub_n02_holds` |
| pr8l2incub_n02 | `Spec` | `prism 8 2` | 2 | 4 | `Pr8l2Main`: `pr8l2incub_n02_holds` |
| pr12l3incub_n02 | `Spec` | `prism 12 3` | 2 | 6 | `Pr12l3Main`: `pr12l3incub_n02_holds` |
| pr6l15incub_n02 | `Spec` | `prism 6 (3/2)` | 2 | 3 | `Pr6l15Main`: `pr6l15incub_n02_holds` |
| ap4incub_n02 | `SpecAp` | `antiprism 4` | 2 | `2 * antiH 4` $=2^{3/4}$ | `Ap4Main`: `ap4incub_n02_holds` |
| ap5incub_n02 | `SpecAp` | `antiprism 5` | 2 | `2 * antiH 5` $=\sqrt{2+2\sqrt5/5}$ | `Ap5Main`: `ap5incub_n02_holds` |
| pr3l3incub_n02 | `SpecPr3` | `prism 3 3` | 2 | a root of `p3l3Poly` (degree 16) in $[2.67509,2.67510]$ | `Pr3Main`: `pr3l3incub_n02_holds` |
| pr3incub_n02 | `SpecS4` | `prism 3 1` | 2 | $\sqrt6/2$ | `Pr3l1Main`: `pr3incub_n02_holds` |
| pr8l3incub_n02 | `SpecS4` | `prism 8 3` | 2 | $(4+3\sqrt2)/2$ | `Pr8l3Main`: `pr8l3incub_n02_holds` |
| pr6l3incub_n02 | `SpecS4p6` | `prism 6 3` | 2 | $(\sqrt2+2\sqrt6)/2$ | `Pr6l3Main`: `pr6l3incub_n02_holds` |
| pr6l2incub_n02 | `Pr6l2Spec` | `prism 6 2` | 2 | $(\sqrt2+2\sqrt6)/2$ | `Pr6l2Main`: `pr6l2incub_n02_holds` |
| pr5l2incub_n02 | `Pr5l2Spec` | `prism 5 2` | 2 | $(\sqrt{650+290\sqrt5}-15-5\sqrt5)/4$ | `Pr5l2Main`: `pr5l2incub_n02_holds` |
| pr5l15incub_n02 | `Pr5l15Spec` | `prism 5 (3/2)` | 2 | $(\sqrt{650+290\sqrt5}-15-5\sqrt5)/4$ | `Pr5l15Main`: `pr5l15incub_n02_holds` |
| pr5l3incub_n02 | `SpecCd` | `prism 5 3` | 2 | 3 | `Pr5l3Main`: `pr5l3incub_n02_holds` |
| ap6incub_n02 | `SpecApW` | `antiprism 6` | 2 | $(\sqrt2+\sqrt6)/2$ | `Ap6Main`: `ap6incub_n02_holds` |
| ap8incub_n02 | `SpecApW` | `antiprism 8` | 2 | `2 * circR 8 * cos (π / 16)` | `Ap8Main`: `ap8incub_n02_holds` |
| ap12incub_n02 | `SpecAp12` | `antiprism 12` | 2 | `2 * circR 12 * cos (π / 24)` | `Ap12Main`: `ap12incub_n02_holds` |
| pr5l3incub_n03 | `SpecPlateau` | `prism 5 3` | 3 | 3 | `PlateauMain`: `pr5l3incub_n03_holds` |
| ap12incub_n03 | `SpecPlateau` | `antiprism 12` | 3 | `2 * circR 12 * cos (π / 24)` | `PlateauMain`: `ap12incub_n03_holds` |
| ap12incub_n04 | `SpecPlateau` | `antiprism 12` | 4 | `2 * circR 12 * cos (π / 24)` | `PlateauMain`: `ap12incub_n04_holds` |

For `pr3l3incub_n02` three more theorems complete the claim: `pr3l3incub_n02_both` (`All.lean`: the same `s` with and without reflections), and, in `Pr3Unique.lean`, `p3l3Poly_root_unique` (the polynomial has only one root in the interval) and `pr3l3incub_n02_unique`. That this root is the largest real root, and that the polynomial is irreducible, is not in Lean; `paper/p2/make_data.py` checks both with sympy.

### What to read, and what the kernel checks

To check what is claimed, read `Fits`, `FitsRefl`, `IsMinEdge`, `IsMinEdgeRefl` and `cube` in `Formal/Spec.lean`, the definitions at the head of `NS5L/Spec.lean`, and the claims in the files of the second column. Everything else is checked by the kernel.

The lower bounds use box trees over the rotations. The trees are lists of integer tokens in generated files (`NS5L/<Case>Side/`, `<Case>Cap/` and similar) and are run inside the kernel (`decide +kernel`). They were written by Python scripts of the authors' working tree (`pp/newsolids/ns5l/`, named in the opening comment of each generated file), which are not included here: nothing they compute is trusted, since a wrong tree would fail the check.

### Files and comments

743 new `.lean` files: 598 generated and 145 written by hand. The other 22 modules of `PackLean` in the closure of `NS5L.All` were already in this repository; 19 of them are byte-identical to the files of the working tree and 3 (`D28/Core`, `D16/Core`, `D16/CoverCore`) are the English copies published earlier, which differ in comments only.

In the 13 files that state the claims (`Spec*.lean`, `Pr5l2Spec`, `Pr5l15Spec`, `Pr6l2Spec`, `All`) the comments were translated into English and brought up to date (for example, where a comment still said that a proof was to follow); these copies are identical to the working tree after removing comments. The comments of the other 730 files are in Japanese, except in `Pr3Unique.lean`, which was written in English; this is as in most of the files of v1.0 (in the generated files, a header and one line per definition). These 730 files are byte-identical to the authors' working tree at commit e838025a0. The Lean code itself contains no Japanese.

Some comments cite the authors' internal notes (paths beginning with `plan/`) and, in a few opening comments, say "before review"; the reviews made since are listed in [review_log.md](../docs/review_log.md#v140).

### Build

In `lean/`, after `lake exe cache get`:

```
lake build PackLean.NS5L.All
```

This single command is how a reader reproduces the build. The times and memory figures reported for v1.4.0 (here and in the paper) were measured differently: a driver script started the modules one at a time in dependency order, at most three at once, limited by an estimate of memory. Use them only as a rough guide for your own machine.

The whole closure was built in a copy of this bundle (`lean/` copied without `.lake`; the compiled files of Mathlib `9d581dff…` for Lean 4.36.0-rc2 are those of the cache, copied from another folder of the same machine) from 2026-12-14 04:13 to 2026-12-14 09:51 (JST), by `lake build <module>` for each module after its imports, up to three at a time: all 765 modules, with no failure. The sum of the module times is 50,136 s; the longest module was `NS5L.Pr5l15NearD` (2,563 s) and the largest memory peak that of `NS5L.All` (18.9 GB). The 79 axiom lines of the log (61 printed by `NS5L/All.lean`, 18 by modules it imports; 72 different theorems) list only `propext`, `Classical.choice`, `Quot.sound`. The log, one line per module with its time and peak memory and the axiom lines at the end, is [`build_log_ns5l.txt`](build_log_ns5l.txt). The same closure had been built before, on 13 December 2026, from a clean clone of the authors' working tree (the same code, with the 13 files still in Japanese), also with no failure.

## Added in v1.5.0

v1.5.0 adds new Lean sources without changing any existing `.lean` files. `build.py` adds the `tetm` target; `PackLean.lean`, `N2All` and the other targets do not import or build the new sources. File paths in the Lean discussion below abbreviate `PackLean/` (under `lean/`) unless otherwise stated.

| claim | main theorem | module | build (in `lean/`) |
|---|---|---|---|
| icointet_n02 (third proof) | `PackLean.Formal.Cases.IcoTetM.icointet_n02_proof` | [`PackLean/Formal/Cases/IcoTetM.lean`](PackLean/Formal/Cases/IcoTetM.lean) | `python build.py tetm` |
| cubintet_n02 (third proof) | `PackLean.Formal.Cases.CubTetM.cubintet_n02_proof` | [`PackLean/Formal/Cases/CubTetM.lean`](PackLean/Formal/Cases/CubTetM.lean) | `python build.py tetm` |

**Mixed leaves (`D28/CoreM.lean`, `D28/MixCore.lean`, `Formal/TetFarKM.lean`).** An accepted leaf of v1.0 fixes one vertex of the piece for the direction `n` and one for each of the three container faces other than the top one, and shows that the resulting lower bound is nonnegative on the box. In these records each mixed leaf `M` lists five vertices for each of the four slots. Each weight is an affine function of the five box coordinates with integer coefficients divided by a common denominator of 2^40. The kernel checks that on the box the weights of a slot are nonnegative and sum to 1, and that the mixed polynomial has a nonnegative lower bound (`MixCore.mixOk`). `MixCore` is a copy without Mathlib of `RD2.MixFast.Pack2.mixOk`; `TetFarKM.mixOk_eq` proves that both return the same value, and `RD2/MixPackSound.lean` (on `RD2/TetMix`, `TetMixBox`, `MixFast`, `MixFastSound`) proves that an accepted leaf is sound. `TetFarKM.far_certM` then gives the same far statement `TetCert` as `TetCover.far_cert`. The discarded leaves are looked up in one shared table as in v1.2.0 (46 rows for icointet, 72 for cubintet).

| case | leaves (A, M, D, L) | far modules | Sum of elapsed times, all far modules | segment modules only | largest peak of one module |
|---|---|---|---|---|---|
| icointet, v1.2.0 | 21,091 (14,426, 0, 6,633, 32) | 212 | 8,506 s | 8,299 s | 2.65 GB |
| icointet, v1.5.0 | 5,753 (108, 1,894, 3,735, 16) | 113 | 3,302 s (0.39) | 1,920 s (0.23) | 8.73 GB |
| cubintet, v1.2.0 | 63,891 (42,965, 0, 20,893, 33) | 617 | 40,576 s | 40,091 s | 2.85 GB |
| cubintet, v1.5.0 | 13,109 (278, 6,996, 5,815, 20) | 374 | 16,103 s (0.40) | 12,960 s (0.32) | 9.6 GB |

The times sum the elapsed duration of the last successful build of each module, one `lake build` at a time, on the authors' machine, on different days under different loads (v1.2.0: 2026-12-01; v1.5.0: 2026-12-02 to 12-04). Attempts stopped by a memory limit took another 908 s (icointet) and 288 s (cubintet) and are not counted. Part of the gain comes from shorter segments: on the first pair group of icointet, cutting the v1.2.0 tree into segments of 5 leaves instead of 20 alone gave 0.85. **The memory need is larger than in v1.2.0**: the segment modules peak at 0.95 GB, but the 40 pair modules (`K/Far000`, …) and `K/Far` import `TetFarKM` and with it Mathlib, and peaked at 8.4–9.6 GB (2.1–2.3 GB in v1.2.0); the case modules peaked at about 10–11 GB. Do not build them in parallel: a plain `lake build` of a case module does.

**How the new far region is joined.** `Formal/Cases/IcoTetM.lean` and `CubTetM.lean` differ from `IcoTetS.lean` and `CubTetS.lean` in the import of the far region, the namespace, the check `htab` of the shared table, the type of the pairs (`PairM`) and the last step (`TetFarKMCase.tet_caseM` in place of `TetCase.tet_case`, with the same conclusion). The constants, the local regions and the upper bound are those of v1.0. The types of the six main theorems (v1.0, v1.2.0, v1.5.0, two cases each) were compared in Lean as stored expressions: they are the constants `icointet_n02` and `cubintet_n02` of `Formal/Spec.lean`.

**Records (paths relative to the bundle root).** The M trees are the records `certificates/d28_icointet_far_w4m` and `d28_cubintet_far_w4m`, made by `verifier/d28_tetmix.py run` on the `n` boxes of `d28_<case>_far_w4`. `replay` checks every leaf and the cover by the rotation boxes with integers only; that the `n` boxes are those of `d28_<case>_far_w4` is checked by `d28_tetmix_tests.py`, which also feeds `replay` ten records with one error each (all refused). The Lean proof does not use these files.

**Build in a copy of this bundle.** The import closures of the two case modules (615 modules of `PackLean`) were built in a copy of this bundle from 2026-12-15 08:05 to 2026-12-15 12:51 (JST), by `lake build <module>` for each module after its imports, up to two at a time, next to other jobs on the same machine; Mathlib was taken already built from another folder. All 615 modules passed. The sum of the module times is 31,130 s; the far modules (114 and 375 modules of `D28/IcoM` and `D28/CubM`) took 3,036 s and 13,108 s of it, against 3,302 s and 16,103 s in the table above (one module at a time). The largest memory peak was that of `Formal.Cases.CubTetM` (10.9 GB). Then `python build.py tetm` was run in the same copy: 492 of 492 as expected; every module was already built, so its times are not build times. The 24 axiom lines of the two case modules list only `propext`, `Classical.choice`, `Quot.sound`. The log is [`build_log_tetm.txt`](build_log_tetm.txt).

## Source identity

The import closure of `PackLean.Formal.N2All` has 3,951 modules: 3,693 are stored here and 258 are the generated dodintet modules above. `sources_vs_worktree.tsv` lists every file with its SHA-256 and its relation to the authors' working tree (in its source column, `v040` is the authors' name of a staging directory; no v0.4.0 was released): 3,636 of the 3,693 closure files are byte-identical to the files that were built for the results; the other 57 are the English copies already published in v0.3.0 (53) or made for the four enclosures of v1.0.0 (4, `D44/*/Data.lean`, whose header comment cites the English verifier) and are identical to the working tree after removing comments. The byte-identical files keep the authors' comments, which are partly in Japanese (3,449 files); the Lean code itself contains no Japanese. `build_log.txt` records the build of 2026-11-25 in the authors' working tree, whose sources are those of this directory (byte-identical, or identical apart from comments for the 57 files above). That build was made after the last source edits (comments in `Spec.lean`, an axiom assertion in `CubDodR.lean`), with the Lake artifact cache disabled; Lake rebuilt every module that imports `Spec.lean` (the modules of `PackLean.Formal`, the hand-written `E3i.BunCore` and `E3i.BunCase`, `PackLean.Formal.N2All`, and the generated `E3i.Bun` and `E3i.NT` modules; the 154 `E3i.Bun` modules were built first, two at a time), one target at a time (`lake build` of `Spec`, each of the 19 case modules, then `N2All`); all 21 targets exited with 0 and every axiom report lists only `propext`, `Classical.choice`, `Quot.sound`. An earlier build of the same day, with the compiled files of the 113 hand-written modules deleted beforehand, also passed. The rest of the closure (the generated certificate modules, the checkers and Mathlib) was reused from earlier builds of the same sources; the 258 generated dodintet modules were rebuilt from scratch on 2026-11-24 (`tools/e3i/README.md`). A single `lake build PackLean.Formal.N2All` with everything to rebuild ran out of memory (91.6 GB); one target at a time the peak was 15.6–26.3 GB (in the final build, a single `lake build` of `Cases.DodTet` that had to rebuild the `E3i.Bun` modules in parallel was also stopped, at 114.7 GB, and those modules were then built two at a time). No build of the nineteen main theorems (`N2All`) from this copy of the repository has been made; the v1.2.0 additions `tets` and `A15` were built in a copy of this bundle (see Added in v1.2.0).

**v1.1.0.** The 166 added files (above) are listed in both tables with the source `v1.1.0 new`. 44 of them are byte-identical to the authors' working tree; the other 122 are the generated `P1k/` modules, whose two-line header comment was translated into English (`v1.1.0 new (header comments translated)`, identical after removing comments). Every line of the v1.0.0 `SHA256SUMS_sources.txt` is unchanged, except those of this README, `build.py` and `tools/check.py`. The relation column of the v1.0 files is that of v1.0.0.

**v1.2.0.** The files added are listed in both tables with a source beginning with `v1.2.0`; those of the chunked route say `v1.2.0 SC1:` and name their origin (the review's file, the review's script, or ours). Every line of the v1.1.1 `SHA256SUMS_sources.txt` is unchanged, except those of this README and `build.py`. The build logs (`build_log*.txt`) are not in the tables.

**v1.3.0.** The 436 files added (422 `.lean` files and the 14 scripts of `tools/a12/`) are listed in both tables with a source beginning with `v1.3.0`. Of the `.lean` files, 413 are byte-identical to the authors' working tree and 9 are the same after removing comments (four translated lines, and the opening comments of five files corrected); the 14 scripts differ from the working tree in their translated comments and messages only (their Python tokens are the same, apart from the corrected text of the two `gen_nears3_*.py`). Every line of the v1.2.0 `SHA256SUMS_sources.txt` is unchanged, except those of this README and `build.py`.

**v1.4.0.** The 743 files of `NS5L/` are listed in both tables with the source `v1.4.0 new`, the 13 translated ones with `v1.4.0 new (comments translated)`. Every line of the v1.3.1 `SHA256SUMS_sources.txt` is unchanged, except that of this README.

**v1.5.0.** The 500 files added are listed in both tables with a source beginning with `v1.5.0`: 7 are byte-identical to the authors' working tree, and 493 are the same after removing comments (the comments were translated into English). Every line of the v1.4.2 `SHA256SUMS_sources.txt` is unchanged, except those of this README and `build.py`.
