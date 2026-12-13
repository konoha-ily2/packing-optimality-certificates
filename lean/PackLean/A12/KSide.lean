import PackLean.A12.KSideB
import PackLean.A12.NearQxSound
import PackLean.A12.NearS3K

/-!
# A14 stage 3: the `K` side as real numbers, for the pairs over `ℚ(√5)` (the frame and `kside_gen`)

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §23
(`plan/A14s2_review.md`, item 2 of "to fix").  `NearS3K.lean`, `LExt.lean`, `KTab.lean` are not changed.

`Test/DodDodK.lean` (`kside`) and `Test/DodDodUp.lean` (`up_at`) each build the same frame by hand (the root `γ`,
`K`, the bracket, `r5 = kR √5`, `L = K[√D']`, the value of `s0n`) and `kside` reads the facts of dodindod by name
(four candidates, one W group of three).  Here:

* **`FrameB`**: the Bool facts of the frame (what the data file `…KZ` proves by `decide +kernel`).
* **`frame_vals`**, **`lpos_of`**, **`s0n_val`**: the frame as real numbers, once, for both `kside` and `up_at`.
  `S₀ = ((ca + cb √5) / cd) · (γ / lK)`, `s0n = ((ca kR + cb r5) · x) ++ 0` with value `cd kR lK · S₀`.
* **`gens_len`**, **`gen4_val`**, **`s0n_len`**: the lengths of the generators and of `s0n`, and the value
  `kR √5` of `gens[4] = r5 ++ 0`, also once for both (A14s3r, minor item 5).

**Scope** (A14s3r, minor item 1): the statements fix `P.ps = [5]`, five generators with `gens[4] = r5 ++ 0`
(`r5 = kR √5`), table degree 4 (`tab kR 4`) and `S₀ = ((ca + cb √5) / cd) · (γ / lK)`.  So they apply to the pairs
whose field is `ℚ(√5)` (dodindod, icoinico) and not, as they stand, to octinoct (`√2`, `Test/OctOctK.lean`).
* **`kside_wM`**: `NearS.kside_w` with one scale `M j` per W group.
* **`kside_gen`**: the hypotheses `hq`, `hs`, `hez`, `hwR`, `hgz` of `NearS.nearS3_main` from the Bool facts
  (`KSideB.wlenB`, `KSideB.wsgB`, the table, `eZeroT` and `gradZeroTW` for all candidates / all W groups).
-/

set_option maxRecDepth 100000

namespace PackLean.A12.KSide

open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.NearX PackLean.A12.KSideB
open PackLean.A12.NearS (pder wFs SC)
open PackLean.D28 (FE Poly fadd fsmul nth)
open PackLean.D16 (Prob Cand)
open PackLean.A9q.PolySemT (CSem)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal.PolySemG (pEval)

theorem pos_of_signOk {x : ℝ} (h : SignOk 1 x) : 0 < x := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · norm_num at h
  · norm_num at h

/-- The Bool facts of the frame: `Pf` monic with a root in `[gl, gh] / DG`, the bracket `sqb` of `2^kb γ^i`,
the shapes, `Dp > 0`, `r5² = 5 kR²` with `r5 > 0`. -/
structure FrameB (Pf : UP) (gl gh DG : ℤ) (kb : ℕ) (sqb : List (ℤ × ℤ)) (oneK xg Dp r5 : List ℤ) (kR : ℤ) :
    Prop where
  monic : monicOk Pf = true
  root : rootOk Pf gl gh DG = true
  sqb_len : sqb.length = Pf.length - 1
  brk : brkOkK sqb gl gh DG kb = true
  one_eq : oneK = 1 :: List.replicate (Pf.length - 2) 0
  xg_eq : xg = 0 :: 1 :: List.replicate (Pf.length - 3) 0
  hol : oneK.length = Pf.length - 1
  hxl : xg.length = Pf.length - 1
  hdl : Dp.length = Pf.length - 1
  hr5l : r5.length = Pf.length - 1
  dp_pos : ksgn sqb Dp = some 1
  r5_sq : kMul Pf r5 r5 = fsmul (5 * kR * kR) oneK
  r5_pos : ksgn sqb r5 = some 1
  kR_pos : 0 < kR

section frame

variable {Pf : UP} {gl gh DG : ℤ} {kb : ℕ} {sqb : List (ℤ × ℤ)} {oneK xg Dp r5 : List ℤ} {kR : ℤ}

/-- The frame as real numbers at a root `γ` of `Pf` in the interval. -/
theorem frame_vals (F : FrameB Pf gl gh DG kb sqb oneK xg Dp r5 kR) {γ : ℝ}
    (hγ : γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG)) (hf : upEval Pf γ = 0) :
    (KS Pf γ hf F.monic).Brk sqb ((2 : ℝ) ^ kb) ∧ upEval oneK γ = 1 ∧ upEval xg γ = γ ∧
      0 < upEval Dp γ ∧ upEval r5 γ = (kR : ℝ) * √5 := by
  set K := KS Pf γ hf F.monic with hK
  have hb : K.Brk sqb ((2 : ℝ) ^ kb) := brk_K F.sqb_len F.brk hγ
  have hKb : (0 : ℝ) < 2 ^ kb := by positivity
  have sgn : ∀ {a : FE}, K.good a → ksgn sqb a = some 1 → 0 < K.val a := fun {a} ha h =>
    pos_of_signOk (ksgn_spec hb hKb (fun a h => KS_zero a h) ha h)
  have h1v : upEval oneK γ = 1 := by rw [F.one_eq]; simp [upEval_replicate_zero]
  have hxv : upEval xg γ = γ := by rw [F.xg_eq]; simp [upEval_replicate_zero]
  have hDpos : 0 < upEval Dp γ := sgn (a := Dp) F.hdl F.dp_pos
  have hkR : (0 : ℝ) < kR := by exact_mod_cast F.kR_pos
  have hr5p : 0 < upEval r5 γ := sgn (a := r5) F.hr5l F.r5_pos
  have hr5sq : upEval r5 γ ^ 2 = ((kR : ℝ) * √5) ^ 2 := by
    have h := congrArg K.val F.r5_sq
    have e1 : K.val (kMul Pf r5 r5) = upEval r5 γ * upEval r5 γ := K.val_mul (a := r5) (b := r5) F.hr5l F.hr5l
    have e2 : K.val (fsmul (5 * kR * kR) oneK) = ((5 * kR * kR : ℤ) : ℝ) * upEval oneK γ := K.val_smul _ _
    rw [e1, e2, h1v] at h
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sq, h]
    push_cast
    ring
  have hr5 : upEval r5 γ = (kR : ℝ) * √5 := by
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).1 hr5sq
    rwa [abs_of_pos hr5p, abs_of_pos (mul_pos hkR (Real.sqrt_pos.2 (by norm_num)))] at h
  exact ⟨hb, h1v, hxv, hDpos, hr5⟩

/-- A positive sign check in `L` (`lsgF`) is a positive value. -/
theorem lpos_of {γ : ℝ} {hf : upEval Pf γ = 0} {hm : monicOk Pf = true}
    (hb : (KS Pf γ hf hm).Brk sqb ((2 : ℝ) ^ kb)) (hdl : Dp.length = Pf.length - 1)
    (hDpos : 0 < upEval Dp γ) {x : FE} (hx : x.length = 2 * (Pf.length - 1))
    (h : lsgF Pf sqb Dp x = some 1) : 0 < (LS Pf γ hf hm Dp hdl hDpos.le).val x := by
  have hKb : (0 : ℝ) < 2 ^ kb := by positivity
  have h1 : (x.take (Pf.length - 1)).length = Pf.length - 1 := by simp only [List.length_take]; omega
  have h2 : (x.drop (Pf.length - 1)).length = Pf.length - 1 := by simp only [List.length_drop]; omega
  have h' : qsgn (kMul Pf) (ksgn sqb) Dp (x.take (Pf.length - 1)) (x.drop (Pf.length - 1)) = some 1 := h
  have hv := pos_of_signOk (LS_sgn hb hKb hdl hDpos h1 h2 h')
  rw [LS_val]
  linarith only [hv, mul_comm (upEval (x.drop (Pf.length - 1)) γ) (√(upEval Dp γ))]

/-- The value of `s0n = ((ca kR + cb r5) x) ++ 0`: `cd kR lK · S₀` with `S₀ = ((ca + cb √5) / cd) · (γ / lK)`. -/
theorem s0n_val {γ : ℝ} {hf : upEval Pf γ = 0} {hm : monicOk Pf = true} (hdl : Dp.length = Pf.length - 1)
    (hD0 : 0 ≤ upEval Dp γ) (hol : oneK.length = Pf.length - 1) (hxl : xg.length = Pf.length - 1)
    (hr5l : r5.length = Pf.length - 1) (h1v : upEval oneK γ = 1) (hxv : upEval xg γ = γ)
    (hr5 : upEval r5 γ = (kR : ℝ) * √5) {ca cb cd lK : ℤ} (hcd : cd ≠ 0) (hlK : lK ≠ 0) {s0n : List ℤ}
    (hs : s0n = kMul Pf (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) xg ++ List.replicate (Pf.length - 1) 0) :
    (LS Pf γ hf hm Dp hdl hD0).val s0n =
      ((cd * kR * lK : ℤ) : ℝ) * ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) := by
  set K := KS Pf γ hf hm with hK
  have hz0 : upEval (List.replicate (Pf.length - 1) 0) γ = 0 := upEval_replicate_zero _ γ
  have ga : K.good (fsmul (ca * kR) oneK) := K.good_smul _ hol
  have gb : K.good (fsmul cb r5) := K.good_smul _ hr5l
  have gk : K.good (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) := K.good_add ga gb
  have lm : (kMul Pf (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) xg).length = Pf.length - 1 := K.good_mul gk hxl
  have vm : upEval (kMul Pf (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) xg) γ =
      ((ca : ℝ) * kR + cb * ((kR : ℝ) * √5)) * γ := by
    have e1 : K.val (kMul Pf (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) xg) =
        K.val (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) * K.val xg := K.val_mul gk hxl
    have e2 : K.val (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) =
        K.val (fsmul (ca * kR) oneK) + K.val (fsmul cb r5) := K.val_add ga gb
    have e3 : K.val (fsmul (ca * kR) oneK) = ((ca * kR : ℤ) : ℝ) * upEval oneK γ := K.val_smul _ _
    have e3' : K.val (fsmul cb r5) = ((cb : ℤ) : ℝ) * upEval r5 γ := K.val_smul _ _
    have e4 : K.val xg = γ := hxv
    refine e1.trans ?_
    rw [e2, e3, e3', e4, hr5, h1v]; push_cast; ring
  have hcd' : (cd : ℝ) ≠ 0 := by exact_mod_cast hcd
  have hlK' : (lK : ℝ) ≠ 0 := by exact_mod_cast hlK
  have key : ((cd : ℝ) * kR * lK) * ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) =
      ((ca : ℝ) * kR + cb * ((kR : ℝ) * √5)) * γ := by
    field_simp
  rw [hs, LS_val_append lm, hz0, vm]; push_cast
  linear_combination (-1 : ℝ) * key

/-- Every generator has the length checked by `lensB`. -/
theorem gens_len {n : ℕ} {gens : List (List ℤ)} (hgl : lensB n gens = true) :
    ∀ g < gens.length, (nth gens g []).length = n := by
  intro g hg
  simp only [lensB, List.all_eq_true, decide_eq_true_eq] at hgl
  have hm : nth gens g [] ∈ gens := by unfold nth; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
  exact hgl _ hm

/-- The value of the generator `gens[4] = r5 ++ 0`: `kR √5`. -/
theorem gen4_val {γ : ℝ} {hf : upEval Pf γ = 0} {hm : monicOk Pf = true} (hdl : Dp.length = Pf.length - 1)
    (hD0 : 0 ≤ upEval Dp γ) (hr5l : r5.length = Pf.length - 1) (hr5 : upEval r5 γ = (kR : ℝ) * √5)
    {gens : List (List ℤ)} (r_eq : nth gens 4 [] = r5 ++ List.replicate (Pf.length - 1) 0) :
    (LS Pf γ hf hm Dp hdl hD0).val (nth gens 4 []) = ((kR : ℤ) : ℝ) * √((5 : ℕ) : ℝ) := by
  rw [r_eq, LS_val_append hr5l, upEval_replicate_zero, hr5]; push_cast; ring

/-- The length of `s0n = ((ca kR + cb r5) x) ++ 0`. -/
theorem s0n_len (hm : monicOk Pf = true) {ca cb : ℤ} {s0n : List ℤ}
    (hs : s0n = kMul Pf (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) xg ++ List.replicate (Pf.length - 1) 0) :
    s0n.length = 2 * (Pf.length - 1) := by
  rw [hs, List.length_append, length_kMul hm, List.length_replicate]; omega

end frame

noncomputable section

variable {C : CSem}

/-- **`NearS.kside_w` with one scale per W group**: `wR j k = val (ω j k) / M j`. -/
theorem kside_wM {one : FE} (hone : C.good one) (hone1 : C.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, C.good (nth gens g []) ∧ C.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk C.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} (hk : k ≠ 0) {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {zK : FE → Bool} (hz : ∀ {x}, C.good x → zK x = true → C.val x = 0)
    {s2 : ℤ} (hs2 : s2 ≠ 0) {s0 : FE} (hs0 : C.good s0) {S0 : ℝ} (hS0 : C.val s0 = s2 * S0)
    {P : Prob} (hps : P.ps = [p]) {cands : List Cand} {Wl : List (List (ℕ × ℕ))} {eta : ℤ}
    {om : ℕ → ℕ → FE} {M : ℕ → ℝ} (hM : ∀ j < Wl.length, 0 < M j)
    (hw : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], C.good (om j x.1) ∧
      PackLean.Formal.PolySemG.WF [p] (F0P P (nth cands x.1 cd0)) ∧
      PackLean.Formal.PolySemG.WF [p] (GP P (nth cands x.1 cd0)))
    (hsg : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < C.val (om j x.1) ∧
      ((x.2 : ℝ) - (eta : ℝ)) * M j ≤ C.val (om j x.1) ∧ C.val (om j x.1) ≤ ((x.2 : ℝ) + (eta : ℝ)) * M j)
    (hgr : ∀ j < Wl.length, ∀ i < 3,
      gradZeroTW C.mul zK C.zero tab k d s2 s0 i (wFs P cands (om j) (nth Wl j [])) = true) :
    (∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < C.val (om j x.1) / M j ∧
      |C.val (om j x.1) / M j - (x.2 : ℝ)| ≤ (eta : ℝ)) ∧
    (∀ j < Wl.length, ∀ i < 3, ((nth Wl j []).map (fun x : ℕ × ℕ => C.val (om j x.1) / M j *
      (pEval P.ps (pder i (F0P P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3) -
        S0 * pEval P.ps (pder i (GP P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3)))).sum = 0) := by
  refine ⟨fun j hj x hx => ?_, fun j hj i hi => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hsg j hj x hx
    have hMj := hM j hj
    refine ⟨div_pos h0 hMj, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hMj]; linarith only [h1]
    · rw [sub_le_iff_le_add, div_le_iff₀ hMj]; linarith only [h2]
  · have hw' : ∀ y ∈ wFs P cands (om j) (nth Wl j []), C.good y.1 ∧
        PackLean.Formal.PolySemG.WF [p] y.2.1 ∧ PackLean.Formal.PolySemG.WF [p] y.2.2 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      dsimp only
      exact hw j hj x hx
    have h := gradZeroTW_spec hone hone1 hg hlen hh hr hk ha4 ha3 hz hs2 hs0 hS0 i hw' (hgr j hj i hi)
    simp only [wFs, List.map_map, Function.comp_def] at h
    rw [hps]
    exact sum_div_zero (nth Wl j []) (fun x : ℕ × ℕ => C.val (om j x.1))
      (fun x : ℕ × ℕ => pEval [p] (pder i (F0P P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3) -
        S0 * pEval [p] (pder i (GP P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3)) (M j) h

end

#assert_std_axioms PackLean.A12.KSide.frame_vals PackLean.A12.KSide.lpos_of PackLean.A12.KSide.s0n_val
  PackLean.A12.KSide.kside_wM

section kside

variable {Pf : UP} {gl gh DG : ℤ} {kb : ℕ} {sqb : List (ℤ × ℤ)} {oneK xg Dp r5 : List ℤ} {kR : ℤ}

set_option maxHeartbeats 800000 in
/-- **The `K` side of a near region, for the pairs over `ℚ(√5)`** (`P.ps = [5]`, `gens[4] = r5 ++ 0`, table
degree 4; not octinoct): `(p*, S₀)` is in the `(q, s)` box, every candidate has
`F⁰_k(p*) − S₀ G_k(p*) = 0`, and every W group has real weights within `eta` of its integers with gradZero. -/
theorem kside_gen (F : FrameB Pf gl gh DG kb sqb oneK xg Dp r5 kR)
    {lK ca cb cd : ℤ} (hlK : 0 < lK) (hcd : 0 < cd)
    {oneL s0n : List ℤ} {gens : List (List ℤ)} {tab : List TRow}
    (hl5 : gens.length = 5) (hgl : lensB (2 * (Pf.length - 1)) gens = true)
    (oneL_eq : oneL = oneK ++ List.replicate (Pf.length - 1) 0)
    (r_eq : nth gens 4 [] = r5 ++ List.replicate (Pf.length - 1) 0)
    (s0n_eq : s0n = kMul Pf (fadd (fsmul (ca * kR) oneK) (fsmul cb r5)) xg ++ List.replicate (Pf.length - 1) 0)
    (head : headOk oneL gens tab = true)
    (rows : rowsOk (lmul Pf Dp) gens tab 1 (tab.length - 1) = true)
    (W_pos : lsgF Pf sqb Dp (nth gens 3 []) = some 1)
    {P : Prob} (hps : P.ps = [5]) {XS : SC} {cands : List Cand} {Wl : List (List (ℕ × ℕ))} {eta : ℤ}
    (qbox : ∀ i < 3,
      lsgF Pf sqb Dp (fadd (fsmul XS.D (nth gens i [])) (fsmul (-(nth XS.qlo i 0)) (nth gens 3 []))) = some 1 ∧
      lsgF Pf sqb Dp (fadd (fsmul (nth XS.qhi i 0) (nth gens 3 [])) (fsmul (-XS.D) (nth gens i []))) = some 1)
    (sbox :
      lsgF Pf sqb Dp (fadd (fsmul XS.D s0n) (fsmul (-(cd * kR * lK * nth XS.qlo 3 0)) oneL)) = some 1 ∧
      lsgF Pf sqb Dp (fadd (fsmul (cd * kR * lK * nth XS.qhi 3 0) oneL) (fsmul (-XS.D) s0n)) = some 1)
    (ez_all : ∀ k < cands.length, wfB (F0P P (nth cands k cd0)) = true ∧ wfB (GP P (nth cands k cd0)) = true ∧
      eZeroT (lmul Pf Dp) (lzero Pf) (List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0)
        tab kR 4 (cd * kR * lK) s0n (F0P P (nth cands k cd0)) (GP P (nth cands k cd0)) = true)
    {omL : List (List (List ℤ))} {mL : List (List ℤ)}
    (wlen : wlenB (2 * (Pf.length - 1)) cands.length Wl omL mL = true)
    (wsg : wsgB (lsgF Pf sqb Dp) Wl eta omL mL = true)
    (gz_all : ∀ j < Wl.length, ∀ i < 3,
      gradZeroTW (lmul Pf Dp) (lzero Pf) (List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0)
        tab kR 4 (cd * kR * lK) s0n i (wFs P cands (fun k => nth (nth omL j []) k []) (nth Wl j [])) = true) :
    ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∃ pst : Fin 3 → ℝ,
      (∀ k : Fin 3, ((nth XS.qlo k 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * pst k ∧
        (XS.D : ℝ) * pst k ≤ ((nth XS.qhi k 0 : ℤ) : ℝ)) ∧
      (((nth XS.qlo 3 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) ∧
        (XS.D : ℝ) * ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) ≤ ((nth XS.qhi 3 0 : ℤ) : ℝ)) ∧
      (∀ k < cands.length,
        pEval P.ps (F0P P (nth cands k cd0)) pst -
          ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) * pEval P.ps (GP P (nth cands k cd0)) pst = 0) ∧
      ∃ wR : ℕ → ℕ → ℝ,
        (∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < wR j x.1 ∧ |wR j x.1 - (x.2 : ℝ)| ≤ (eta : ℝ)) ∧
        (∀ j < Wl.length, ∀ i < 3, ((nth Wl j []).map (fun x : ℕ × ℕ => wR j x.1 *
          (pEval P.ps (pder i (F0P P (nth cands x.1 cd0))) pst -
            ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) *
              pEval P.ps (pder i (GP P (nth cands x.1 cd0))) pst))).sum = 0) := by
  obtain ⟨γ, hγ, hf⟩ := root_exists_of_rootOk F.root
  refine ⟨γ, hγ, hf, ?_⟩
  obtain ⟨hb, h1v, hxv, hDpos, hr5⟩ := frame_vals F hγ hf
  have hz0 : upEval (List.replicate (Pf.length - 1) 0) γ = 0 := upEval_replicate_zero _ γ
  have hkR : (0 : ℝ) < kR := by exact_mod_cast F.kR_pos
  set S := LS Pf γ hf F.monic Dp F.hdl hDpos.le with hS
  have hzL : ∀ {x : FE}, S.good x → lzero Pf x = true → S.val x = 0 := fun {x} _ h => LS_zero h
  have lpos : ∀ {x : FE}, x.length = 2 * (Pf.length - 1) → lsgF Pf sqb Dp x = some 1 → 0 < S.val x :=
    fun {x} hx h => lpos_of hb F.hdl hDpos hx h
  have hoL : oneL.length = 2 * (Pf.length - 1) := by
    rw [oneL_eq, List.length_append, F.hol, List.length_replicate]; omega
  have hsL : s0n.length = 2 * (Pf.length - 1) := s0n_len F.monic s0n_eq
  have len_g : ∀ g < gens.length, (nth gens g []).length = 2 * (Pf.length - 1) := gens_len hgl
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := fun g hg => LS_good_of_len (len_g g hg)
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g := fun g h => ⟨good_g g h, rfl⟩
  have hone : S.good oneL := LS_good_of_len hoL
  have hone1 : S.val oneL = 1 := by
    rw [oneL_eq, hS, LS_val_append F.hol, hz0, h1v]; ring
  have ha4 : a 4 = ((kR : ℤ) : ℝ) * √((5 : ℕ) : ℝ) :=
    gen4_val (hf := hf) (hm := F.monic) F.hdl hDpos.le F.hr5l hr5 r_eq
  have g3 : S.good (nth gens 3 []) := good_g 3 (by rw [hl5]; norm_num)
  have ha3 : 0 < a 3 := lpos (len_g 3 (by rw [hl5]; norm_num)) W_pos
  have kne : (kR : ℤ) ≠ 0 := F.kR_pos.ne'
  have s2pos : (0 : ℤ) < cd * kR * lK := mul_pos (mul_pos hcd F.kR_pos) hlK
  have s2ne : (cd * kR * lK : ℤ) ≠ 0 := s2pos.ne'
  have hs0g : S.good s0n := LS_good_of_len hsL
  have hs0v : S.val s0n = ((cd * kR * lK : ℤ) : ℝ) * ((((ca : ℝ) + cb * √5) / cd) * (γ / lK)) :=
    s0n_val F.hdl hDpos.le F.hol F.hxl F.hr5l h1v hxv hr5 hcd.ne' hlK.ne' s0n_eq
  have hrows : rowsOk S.mul gens tab 1 (tab.length - 1) = true := rows
  -- the members of the W groups
  have hW : ∀ j < Wl.length, lsgF Pf sqb Dp (nth mL j []) = some 1 ∧
      (nth mL j []).length = 2 * (Pf.length - 1) ∧ ∀ x ∈ nth Wl j [], x.1 < cands.length ∧
      (nth (nth omL j []) x.1 []).length = 2 * (Pf.length - 1) ∧
      lsgF Pf sqb Dp (nth (nth omL j []) x.1 []) = some 1 ∧
      lsgF Pf sqb Dp (fadd (nth (nth omL j []) x.1 []) (fsmul (-((x.2 : ℤ) - eta)) (nth mL j []))) = some 1 ∧
      lsgF Pf sqb Dp (fadd (fsmul ((x.2 : ℤ) + eta) (nth mL j [])) (fsmul (-1) (nth (nth omL j []) x.1 []))) =
        some 1 := by
    intro j hj
    simp only [wlenB, wsgB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at wlen wsg
    obtain ⟨lm, lx⟩ := wlen j hj
    obtain ⟨sm, sx⟩ := wsg j hj
    refine ⟨sm, lm, fun x hx => ?_⟩
    obtain ⟨x1, x2⟩ := lx x hx
    obtain ⟨⟨s0, s1⟩, s2⟩ := sx x hx
    exact ⟨x1, x2, s0, s1, s2⟩
  obtain ⟨hwR, hgz⟩ := kside_wM (C := S) hone hone1 hg hl5 head hrows (k := kR) kne ha4 ha3.ne'
    (d := 4) (zK := lzero Pf) hzL s2ne hs0g hs0v (P := P) hps (cands := cands) (Wl := Wl)
    (eta := eta) (om := fun j k => nth (nth omL j []) k []) (M := fun j => S.val (nth mL j []))
    (fun j hj => lpos (hW j hj).2.1 (hW j hj).1)
    (fun j hj x hx => by
      obtain ⟨_, _, hx'⟩ := hW j hj
      obtain ⟨hx4, lo, _⟩ := hx' x hx
      exact ⟨LS_good_of_len lo, wf_of_wfB (ez_all _ hx4).1, wf_of_wfB (ez_all _ hx4).2.1⟩)
    (fun j hj x hx => by
      obtain ⟨_, lm, hx'⟩ := hW j hj
      obtain ⟨_, go, p0, p1, p2⟩ := hx' x hx
      have gom : S.good (nth (nth omL j []) x.1 []) := LS_good_of_len go
      have gm : S.good (nth mL j []) := LS_good_of_len lm
      have gs1 : S.good (fsmul (-((x.2 : ℤ) - eta)) (nth mL j [])) := S.good_smul _ gm
      have gs2 : S.good (fsmul ((x.2 : ℤ) + eta) (nth mL j [])) := S.good_smul _ gm
      have gs3 : S.good (fsmul (-1) (nth (nth omL j []) x.1 [])) := S.good_smul _ gom
      have l1 : (fadd (nth (nth omL j []) x.1 []) (fsmul (-((x.2 : ℤ) - eta)) (nth mL j []))).length =
          2 * (Pf.length - 1) := by simp [fadd, fsmul, go, lm]
      have l2 : (fadd (fsmul ((x.2 : ℤ) + eta) (nth mL j [])) (fsmul (-1) (nth (nth omL j []) x.1 []))).length =
          2 * (Pf.length - 1) := by simp [fadd, fsmul, go, lm]
      have v0 := lpos go p0
      have v1 := lpos l1 p1
      have v2 := lpos l2 p2
      rw [S.val_add gom gs1, S.val_smul] at v1
      rw [S.val_add gs2 gs3, S.val_smul, S.val_smul] at v2
      push_cast at v1 v2
      refine ⟨v0, ?_, ?_⟩
      · linarith only [v1]
      · linarith only [v2])
    gz_all
  refine ⟨fun i => a i.val / a 3, ?_, ?_, ?_, fun j k => S.val (nth (nth omL j []) k []) / S.val (nth mL j []),
    hwR, hgz⟩
  · intro k
    have hk3 : (k : ℕ) < 3 := k.isLt
    obtain ⟨h1, h2⟩ := qbox k hk3
    have hk5 : (k : ℕ) < gens.length := by rw [hl5]; omega
    have gk := good_g k hk5
    have lk := len_g k hk5
    have l3 := len_g 3 (by rw [hl5]; norm_num)
    have la : (fadd (fsmul XS.D (nth gens k [])) (fsmul (-(nth XS.qlo k 0)) (nth gens 3 []))).length =
        2 * (Pf.length - 1) := by simp [fadd, fsmul, lk, l3]
    have lb : (fadd (fsmul (nth XS.qhi k 0) (nth gens 3 [])) (fsmul (-XS.D) (nth gens k []))).length =
        2 * (Pf.length - 1) := by simp [fadd, fsmul, lk, l3]
    have v1 := lpos la h1
    have v2 := lpos lb h2
    rw [S.val_add (S.good_smul _ gk) (S.good_smul _ g3), S.val_smul, S.val_smul] at v1
    rw [S.val_add (S.good_smul _ g3) (S.good_smul _ gk), S.val_smul, S.val_smul] at v2
    show _ ≤ (XS.D : ℝ) * (a k / a 3) ∧ (XS.D : ℝ) * (a k / a 3) ≤ _
    rw [mul_div_assoc']
    constructor
    · rw [le_div_iff₀ ha3]; push_cast at v1 ⊢; linarith only [v1]
    · rw [div_le_iff₀ ha3]; push_cast at v2 ⊢; linarith only [v2]
  · obtain ⟨h1, h2⟩ := sbox
    have la : (fadd (fsmul XS.D s0n) (fsmul (-(cd * kR * lK * nth XS.qlo 3 0)) oneL)).length =
        2 * (Pf.length - 1) := by simp [fadd, fsmul, hsL, hoL]
    have lb : (fadd (fsmul (cd * kR * lK * nth XS.qhi 3 0) oneL) (fsmul (-XS.D) s0n)).length =
        2 * (Pf.length - 1) := by simp [fadd, fsmul, hsL, hoL]
    have v1 := lpos la h1
    have v2 := lpos lb h2
    rw [S.val_add (S.good_smul _ hs0g) (S.good_smul _ hone), S.val_smul, S.val_smul, hone1, hs0v] at v1
    rw [S.val_add (S.good_smul _ hone) (S.good_smul _ hs0g), S.val_smul, S.val_smul, hone1, hs0v] at v2
    have hs2 : (0 : ℝ) < ((cd * kR * lK : ℤ) : ℝ) := by exact_mod_cast s2pos
    push_cast at v1 v2 hs2
    constructor
    · by_contra hc
      push_neg at hc
      linarith only [v1, mul_pos hs2 (sub_pos.2 hc)]
    · by_contra hc
      push_neg at hc
      linarith only [v2, mul_pos hs2 (sub_pos.2 hc)]
  · intro k hk
    rw [hps]
    obtain ⟨w1, w2, e⟩ := ez_all k hk
    exact eZeroT_spec hone hone1 hg hl5 head hrows (k := kR) kne ha4 ha3.ne' hzL
      s2ne hs0g hs0v (wf_of_wfB w1) (wf_of_wfB w2) e

end kside

#assert_std_axioms PackLean.A12.KSide.kside_gen

end PackLean.A12.KSide
