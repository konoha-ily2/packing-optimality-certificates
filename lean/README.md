# Lean: formal proofs of the n = 2 cases (v1.0) and the re-check of the arithmetic

A Lean 4 project (`leanprover/lean4:v4.36.0-rc2`, see `lean-toolchain`; Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`, see `lake-manifest.json`). It holds two different things:

1. **Formal proofs of the 19 n = 2 cases (v1.0, `PackLean/Formal/`).** The claims are stated in `PackLean/Formal/Spec.lean` and proved by the last theorem of each case module (`<case>_n02_proof`); `PackLean/Formal/N2All.lean` proves their conjunction `n2_all`. These proofs are checked by the Lean kernel (`decide +kernel` and ordinary proofs): `#assert_std_axioms` (`PackLean/AxiomAudit.lean`, which stops the build otherwise) is applied to each of the 19 main theorems and to `n2_all`, and sixteen of them and `n2_all` are also printed by `#print axioms` (not `dodintet`, `octintet`, `tetintet`); only the three standard axioms `propext`, `Classical.choice`, `Quot.sound` appear (no `Lean.ofReduceBool`, so no `native_decide`). Some imported data modules of the re-check below (27 files) also contain `native_decide` theorems; the main theorems use their definitions only. See [Formal proofs (v1.0)](#formal-proofs-v10) below.
2. **The re-check of the arithmetic of the certificates (v0.1.0–v0.3.0, and the additions of v1.0.0).** It imports nothing outside Lean core: no Mathlib, Std or Batteries (only the formal proofs use Mathlib). **It checks arithmetic only**; what it does not check is listed in [docs/verification.md §6](../docs/verification.md#what-lean-does-not-check). The $n=2$ certificates are proved with `native_decide`, which trusts the Lean compiler; the $n=3$–$5$ substitutions (`PackLean/Plateau/`) and the v1.0.0 upper bounds of octincub_n09 and dodinico_n13 (`PackLean/D87Oct/`, `PackLean/D87Dod/`) use `decide +kernel` only.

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

7. **Read the result.** Success is: every one of the 20 targets prints `passed`, the last line is `== 20/20 as expected, … s total`, the exit code is 0, and every axiom line printed under a target lists only `propext`, `Classical.choice`, `Quot.sound`: either `… depends on axioms: [propext, Classical.choice, Quot.sound]` (`#print axioms`) or `axiom audit: … theorem(s) use only propext, Classical.choice, Quot.sound` (`#assert_std_axioms`). In particular `Lean.ofReduceBool` (`native_decide`) and `sorryAx` must not appear. A target that fails prints `FAILED` and its error lines, and the exit code is 1. `#assert_std_axioms` (`PackLean/AxiomAudit.lean`) also makes a target fail by itself when one of the 19 main theorems or `n2_all` uses another axiom.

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

**The dodintet equality (`PackLean/A9q/`).** `dodintet_s0` is a number in nested square roots, written out in `Formal/SpecEq.lean`, which imports `Formal/Spec.lean` and does not change it. That this number is the root s₀ of the polynomial P of the paper is not proved in Lean (they agree to 79 digits; see the paper). The proof reuses, unchanged, the v1.0 dodintet modules `E3i/Coarse/`, `E3i/Bun/Recs.lean` and `E3i/NT/NTree.lean`; the first stage of `rebuild_x.py` writes these with `tools/e3i/rebuild.py` if they are not there (so step 3 above is needed). 330 modules are generated and not stored (`A9q/GenX/` 101, `A9q/BunX/` 153, `A9q/LocalXK/` 76); `rebuild_x.py` writes them, compares them with `tools/a9q/sha256_a9q.txt` (it stops at the first difference), builds `PackLean.A9q.Main` and prints the axioms of its three checked theorems. The stages, the module order and the generated files are described in [tools/a9q/README.md](tools/a9q/README.md). On the authors' machine one `GenX` module took about 11 minutes with a peak of 3.0 GB, one `BunX/F*` module about 1 minute with a peak of 9–10 GB (three at a time exceeded 28 GB), and loading `Main` about 11 GB; with 16 GB of memory keep `--bun-jobs 1`. The whole run, on top of the v1.0.0 build, took 7.8 hours of wall-clock time with `--jobs 3 --bun-jobs 1` (about 20 CPU hours, most of it in `GenX`). `KData.lean` and `LocalXData.lean` are stored; their generators `tools/a9q/export_kdata.py` and `export_local_x.py` are included as they were run, and read the Python modules `d45x_dodintet_common.py` and `d45x_dodintet_local.py` (in `verifier/` here) from `pp/global_opt/`, as in step 3.

**The far region at the equality target (`PackLean/P1k/`).** For the four cases with a symmetric container, `far_eq` states: if the linear programme of the pair is feasible at `(R, t, S)`, then it is feasible at the same `S` for some rotation `Q`, and `S̄ ≤ S` or the chart-0 point of `Q` lies in the cube of half-width `ρ₀` (the constants are in the docstring of each theorem). It is checked from a second far certificate with another leaf rule (rule Ca, `PackLean/RD2/Ca*.lean`: the multipliers of a leaf are affine in the box coordinates). The modules are generated and stored (each carries a header comment; the generator is not part of this repository). In the authors' build the 123 modules took 6,614 s one at a time, and the peak was 16.4 GB with two builds at a time. This does not bring the four equalities into Lean: `S̄ > C₀s₀`, the local region and the upper bound are checked in Python (paper, §6.7).

**Reflections (`Formal/Refl.lean`).** It imports only `Formal/Spec.lean`. For each of the five solids, every container, every `n` and every `s`, `FitsRefl K C n s ↔ Fits K C n s`, hence `IsMinEdgeRefl K C n s ↔ IsMinEdge K C n s`.

## Source identity

The import closure of `PackLean.Formal.N2All` has 3,951 modules: 3,693 are stored here and 258 are the generated dodintet modules above. `sources_vs_worktree.tsv` lists every file with its SHA-256 and its relation to the authors' working tree (in its source column, `v040` is the authors' name of a staging directory; no v0.4.0 was released): 3,636 of the 3,693 closure files are byte-identical to the files that were built for the results; the other 57 are the English copies already published in v0.3.0 (53) or made for the four enclosures of v1.0.0 (4, `D44/*/Data.lean`, whose header comment cites the English verifier) and are identical to the working tree after removing comments. The byte-identical files keep the authors' comments, which are partly in Japanese (3,449 files); the Lean code itself contains no Japanese. `build_log.txt` records the build of 2026-11-25 in the authors' working tree, whose sources are those of this directory (byte-identical, or identical apart from comments for the 57 files above). That build was made after the last source edits (comments in `Spec.lean`, an axiom assertion in `CubDodR.lean`), with the Lake artifact cache disabled; Lake rebuilt every module that imports `Spec.lean` (the modules of `PackLean.Formal`, the hand-written `E3i.BunCore` and `E3i.BunCase`, `PackLean.Formal.N2All`, and the generated `E3i.Bun` and `E3i.NT` modules; the 154 `E3i.Bun` modules were built first, two at a time), one target at a time (`lake build` of `Spec`, each of the 19 case modules, then `N2All`); all 21 targets exited with 0 and every axiom report lists only `propext`, `Classical.choice`, `Quot.sound`. An earlier build of the same day, with the compiled files of the 113 hand-written modules deleted beforehand, also passed. The rest of the closure (the generated certificate modules, the checkers and Mathlib) was reused from earlier builds of the same sources; the 258 generated dodintet modules were rebuilt from scratch on 2026-11-24 (`tools/e3i/README.md`). A single `lake build PackLean.Formal.N2All` with everything to rebuild ran out of memory (91.6 GB); one target at a time the peak was 15.6–26.3 GB (in the final build, a single `lake build` of `Cases.DodTet` that had to rebuild the `E3i.Bun` modules in parallel was also stopped, at 114.7 GB, and those modules were then built two at a time). No build from this copy of the repository has been made.

**v1.1.0.** The 166 added files (above) are listed in both tables with the source `v1.1.0 new`. 44 of them are byte-identical to the authors' working tree; the other 122 are the generated `P1k/` modules, whose two-line header comment was translated into English (`v1.1.0 new (header comments translated)`, identical after removing comments). Every line of the v1.0.0 `SHA256SUMS_sources.txt` is unchanged, except those of this README, `build.py` and `tools/check.py`. The relation column of the v1.0 files is that of v1.0.0.
