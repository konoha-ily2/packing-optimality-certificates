import PackLean.A12.Poly1Sem
import PackLean.A15.GCore

/-!
# A15 stage 1: generator g (a root of Q5) and enclosure of values of polynomials in g

Design notes §0, §2 (N6) (`plan/A15_design.md`, authors' working notes).

* `Q5` (from low degree) = 8g⁵ + 81g⁴ + 188g³ − 156g² − 264g + 171. At the ends of the interval [gLo, gHi]/2²⁰⁰ for g (width 2⁻²⁰⁰)
  Q5 has opposite signs (`rootOk`, `decide +kernel`), so it has a root inside. `gX` is one such root (`Classical.choose`).
  **Only `Q5(gX) = 0` and `gLo/2²⁰⁰ ≤ gX ≤ gHi/2²⁰⁰` are used** (neither uniqueness of the root nor irreducibility of Q5).
* `upIv lo hi D a = (L, H)`: if 0 ≤ lo/D ≤ t ≤ hi/D then L ≤ D^(len a)·a(t) ≤ H (`upIv_spec`).
  The coefficients are split into positive and negative parts; the positive part is evaluated at lo, hi and the negative part at hi, lo (the bad side for each monomial).
  The denominator is D^(len a) (the stage 0 Python uses D^deg; the values agree).
* `cofOk a w`: all coefficients of `upMul Q5 w − a` are 0 ⇒ `upEval a gX = 0` (`cof_zero`).
-/

namespace PackLean.A15

open PackLean.A12

theorem q5_rootOk : rootOk Q5 gLo gHi gD = true := by decide +kernel

theorem exists_gX : ∃ x ∈ Set.Icc ((gLo : ℝ) / gD) ((gHi : ℝ) / gD), upEval Q5 x = 0 :=
  root_exists_of_rootOk q5_rootOk

/-- Generator: a root of Q5 in the interval [gLo, gHi]/2²⁰⁰ (any one). -/
noncomputable def gX : ℝ := Classical.choose exists_gX

theorem gX_mem : gX ∈ Set.Icc ((gLo : ℝ) / gD) ((gHi : ℝ) / gD) := (Classical.choose_spec exists_gX).1
theorem q5_gX : upEval Q5 gX = 0 := (Classical.choose_spec exists_gX).2

theorem gD_pos : (0 : ℝ) < gD := by unfold gD; positivity
theorem gLo_nonneg : (0 : ℝ) ≤ gLo := by unfold gLo; norm_num

theorem gX_nonneg : 0 ≤ gX := le_trans (div_nonneg gLo_nonneg gD_pos.le) gX_mem.1

/-! ## Zero by a cofactor (N6) -/

theorem cofOk_eval {a w : UP} (h : cofOk a w = true) (t : ℝ) :
    upEval a t = upEval Q5 t * upEval w t := by
  have := upEval_of_isZero h t
  rw [upEval_add, upEval_neg, upEval_mul] at this
  linarith

/-- If `a = Q5 · w` with cofactor w, then a(gX) = 0. -/
theorem cof_zero {a w : UP} (h : cofOk a w = true) : upEval a gX = 0 := by
  rw [cofOk_eval h, q5_gX, zero_mul]

/-! ## Value enclosure `upIv` -/

theorem upEvQ_spec (N D : Int) (hD : (D : ℝ) ≠ 0) : ∀ a : UP,
    (upEvQ N D a : ℝ) = (D : ℝ) ^ a.length * upEval a ((N : ℝ) / D)
  | [] => by simp [upEvQ]
  | x :: a => by
    simp only [upEvQ, upEval_cons, List.length_cons]
    push_cast
    rw [upEvQ_spec N D hD a]
    field_simp
    ring

theorem upEval_posNeg (a : UP) (t : ℝ) : upEval a t = upEval (upPosP a) t + upEval (upNegP a) t := by
  induction a with
  | nil => simp [upPosP, upNegP]
  | cons x a ih =>
    simp only [upPosP, upNegP, List.map_cons, upEval_cons] at ih ⊢
    rw [ih]
    have : ((max x 0 : Int) : ℝ) + ((min x 0 : Int) : ℝ) = x := by
      rw [← Int.cast_add, max_add_min]; simp
    linear_combination -this

/-- If all coefficients are ≥ 0, then for t ≥ 0 the value is ≥ 0 and monotone in t. -/
theorem upEval_mono_of_nonneg : ∀ (a : UP), (∀ x ∈ a, 0 ≤ x) → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    0 ≤ upEval a s ∧ upEval a s ≤ upEval a t
  | [], _, _, _, _, _ => by simp
  | x :: a, h, s, t, hs, hst => by
    have hx : (0 : ℝ) ≤ x := by exact_mod_cast h x (by simp)
    obtain ⟨h0, h1⟩ := upEval_mono_of_nonneg a (fun y hy => h y (by simp [hy])) hs hst
    simp only [upEval_cons]
    constructor
    · nlinarith
    · nlinarith

theorem upPosP_nonneg (a : UP) : ∀ x ∈ upPosP a, 0 ≤ x := by
  intro x hx; simp only [upPosP, List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact le_max_right _ _

theorem upEval_upNegP (a : UP) (t : ℝ) : upEval (upNegP a) t = -upEval (upPosP (upNeg a)) t := by
  induction a with
  | nil => simp [upPosP, upNegP, upNeg, upSmul]
  | cons x a ih =>
    simp only [upPosP, upNegP, upNeg, upSmul, List.map_cons, upEval_cons] at ih ⊢
    rw [ih]
    have : ((min x 0 : Int) : ℝ) = -((max (-1 * x) 0 : Int) : ℝ) := by
      rw [← Int.cast_neg]; congr 1; omega
    rw [this]; ring

theorem upEval_posP_mono (a : UP) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    upEval (upPosP a) s ≤ upEval (upPosP a) t :=
  (upEval_mono_of_nonneg _ (upPosP_nonneg a) hs hst).2

theorem upEval_negP_anti (a : UP) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    upEval (upNegP a) t ≤ upEval (upNegP a) s := by
  rw [upEval_upNegP, upEval_upNegP]
  have := upEval_posP_mono (upNeg a) hs hst
  linarith

/-- **Soundness of `upIv`**: if 0 ≤ lo, 0 < D and lo/D ≤ t ≤ hi/D, then L ≤ D^(len a)·a(t) ≤ H. -/
theorem upIv_spec {lo hi D : Int} (hlo : (0 : ℝ) ≤ lo) (hD : (0 : ℝ) < D) (a : UP) {t : ℝ}
    (h1 : (lo : ℝ) / D ≤ t) (h2 : t ≤ (hi : ℝ) / D) :
    ((upIv lo hi D a).1 : ℝ) ≤ (D : ℝ) ^ a.length * upEval a t ∧
    (D : ℝ) ^ a.length * upEval a t ≤ (upIv lo hi D a).2 := by
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hl0 : 0 ≤ (lo : ℝ) / D := div_nonneg hlo hD.le
  have ht0 : 0 ≤ t := le_trans hl0 h1
  have hP : (upPosP a).length = a.length := by simp [upPosP]
  have hN : (upNegP a).length = a.length := by simp [upNegP]
  have hpow : 0 ≤ (D : ℝ) ^ a.length := pow_nonneg hD.le _
  simp only [upIv]
  push_cast
  rw [upEvQ_spec lo D hD0, upEvQ_spec hi D hD0, upEvQ_spec hi D hD0, upEvQ_spec lo D hD0, hP, hN,
    upEval_posNeg a t]
  have a1 := upEval_posP_mono a hl0 h1
  have a2 := upEval_posP_mono a ht0 h2
  have b1 := upEval_negP_anti a hl0 h1
  have b2 := upEval_negP_anti a ht0 h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a1 hpow, mul_le_mul_of_nonneg_left b2 hpow]
  · nlinarith [mul_le_mul_of_nonneg_left a2 hpow, mul_le_mul_of_nonneg_left b1 hpow]

/-- Enclosure of the value of a polynomial in g (over the interval for g). -/

theorem gIv_spec (a : UP) :
    ((gIv a).1 : ℝ) ≤ (gD : ℝ) ^ a.length * upEval a gX ∧
    (gD : ℝ) ^ a.length * upEval a gX ≤ (gIv a).2 :=
  upIv_spec gLo_nonneg gD_pos a gX_mem.1 gX_mem.2

/-- Sign test: if `0 ≤ (gIv a).1` then a(gX) ≥ 0; if `0 < (gIv a).1` then a(gX) > 0. -/
theorem gIv_nonneg {a : UP} (h : 0 ≤ (gIv a).1) : 0 ≤ upEval a gX := by
  have := (gIv_spec a).1
  have hp : 0 < (gD : ℝ) ^ a.length := pow_pos gD_pos _
  have h' : (0 : ℝ) ≤ (gIv a).1 := by exact_mod_cast h
  nlinarith

theorem gIv_pos {a : UP} (h : 0 < (gIv a).1) : 0 < upEval a gX := by
  have := (gIv_spec a).1
  have hp : 0 < (gD : ℝ) ^ a.length := pow_pos gD_pos _
  have h' : (0 : ℝ) < (gIv a).1 := by exact_mod_cast h
  by_contra hc
  nlinarith [not_lt.1 hc]

end PackLean.A15
