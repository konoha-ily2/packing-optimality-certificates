import Mathlib
import PackLean.A12.Poly1

/-!
# A12 F1: the real meaning of `A12.Poly1`

`upEval a t = a₀ + t·(a₁ + t·(…))`. Soundness of the sum, product, derivative, Taylor shift `upHom`,
the bound `upAbs`, the positivity steps `posRun`, and the reduction `upModMonic` (only `f(γ) = 0` is used,
never monicity or irreducibility; design M2).
-/

namespace PackLean.A12

/-- The value of an integer polynomial at a real point. -/
noncomputable def upEval : UP → ℝ → ℝ
  | [], _ => 0
  | x :: a, t => x + t * upEval a t

@[simp] theorem upEval_nil (t : ℝ) : upEval [] t = 0 := rfl
@[simp] theorem upEval_cons (x : Int) (a : UP) (t : ℝ) : upEval (x :: a) t = x + t * upEval a t := rfl

theorem upEval_add (a b : UP) (t : ℝ) : upEval (upAdd a b) t = upEval a t + upEval b t := by
  induction a generalizing b with
  | nil => simp [upAdd]
  | cons x a ih =>
    cases b with
    | nil => simp [upAdd]
    | cons y b => simp only [upAdd, upEval_cons, ih]; push_cast; ring

theorem upEval_smul (c : Int) (a : UP) (t : ℝ) : upEval (upSmul c a) t = c * upEval a t := by
  induction a with
  | nil => simp [upSmul]
  | cons x a ih =>
    simp only [upSmul, List.map_cons, upEval_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem upEval_neg (a : UP) (t : ℝ) : upEval (upNeg a) t = -upEval a t := by
  rw [upNeg, upEval_smul]; push_cast; ring

theorem upEval_mul (a b : UP) (t : ℝ) : upEval (upMul a b) t = upEval a t * upEval b t := by
  induction a with
  | nil => simp [upMul]
  | cons x a ih => simp only [upMul, upEval_add, upEval_smul, upEval_cons, ih]; push_cast; ring

theorem upEval_mulLin (c : Int) (a : UP) (w : ℝ) : upEval (upMulLin c a) w = (c + w) * upEval a w := by
  simp only [upMulLin, upEval_add, upEval_smul, upEval_cons]; push_cast; ring

theorem upEval_append (a b : UP) (t : ℝ) : upEval (a ++ b) t = upEval a t + t ^ a.length * upEval b t := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append, upEval_cons, ih, List.length_cons]; ring

theorem upEval_replicate_zero (k : Nat) (t : ℝ) : upEval (List.replicate k 0) t = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem upEval_zero_head (a : UP) : upEval a 0 = upHead a := by
  cases a <;> simp [upHead]

/-! ## Continuity and derivative -/

theorem hasDerivAt_upEval (a : UP) (t : ℝ) : HasDerivAt (upEval a) (upEval (upDeriv a) t) t := by
  induction a generalizing t with
  | nil => exact (hasDerivAt_const t (0 : ℝ) : HasDerivAt (fun _ => (0 : ℝ)) 0 t)
  | cons x a ih =>
    have h := ((hasDerivAt_id t).mul (ih t)).const_add (x : ℝ)
    have e : upEval (upDeriv (x :: a)) t = 1 * upEval a t + id t * upEval (upDeriv a) t := by
      simp [upDeriv, upEval_add]
    rw [e]
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)

theorem continuous_upEval (a : UP) : Continuous (upEval a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_upEval a t).continuousAt

/-! ## The Taylor shift -/

theorem upEval_hom (c D : Int) (hD : (D : ℝ) ≠ 0) (a : UP) (w : ℝ) :
    upEval (upHom c D a) w = (D : ℝ) ^ a.length * upEval a ((c + w) / D) := by
  induction a with
  | nil => simp [upHom]
  | cons x a ih =>
    simp only [upHom, upEval_add, upEval_mulLin, ih, upEval_cons, List.length_cons, upEval_nil]
    push_cast
    field_simp
    ring

/-! ## Bounds -/

theorem upAbs_nonneg {h : Int} (hh : 0 ≤ h) (a : UP) : 0 ≤ upAbs h a := by
  induction a with
  | nil => simp [upAbs]
  | cons x a ih => simp only [upAbs]; positivity

theorem abs_upEval_le {h : Int} {w : ℝ} (hw : |w| ≤ h) (a : UP) : |upEval a w| ≤ upAbs h a := by
  have hh : (0 : ℝ) ≤ h := (abs_nonneg w).trans hw
  have hh' : 0 ≤ h := by exact_mod_cast hh
  induction a with
  | nil => simp [upAbs]
  | cons x a ih =>
    simp only [upEval_cons, upAbs]
    push_cast
    have h0 : (0 : ℝ) ≤ upAbs h a := by exact_mod_cast upAbs_nonneg hh' a
    calc |(x : ℝ) + w * upEval a w| ≤ |(x : ℝ)| + |w| * |upEval a w| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(x : ℝ)| + h * upAbs h a := by gcongr
      _ = _ := rfl

theorem upPosNear_spec {h : Int} {a : UP} (hp : upPosNear h a = true) {w : ℝ} (hw : |w| ≤ h) :
    0 < upEval a w := by
  cases a with
  | nil => simp [upPosNear] at hp
  | cons x a =>
    simp only [upPosNear, decide_eq_true_eq] at hp
    have hh : (0 : ℝ) ≤ h := (abs_nonneg w).trans hw
    have hb := abs_upEval_le hw a
    have hp' : (h : ℝ) * upAbs h a < x := by exact_mod_cast hp
    have : |w * upEval a w| ≤ h * upAbs h a := by
      rw [abs_mul]; exact mul_le_mul hw hb (abs_nonneg _) hh
    simp only [upEval_cons]
    linarith [neg_abs_le (w * upEval a w)]

theorem posStep_spec {a : UP} {c h D : Int} (hp : posStep a c h D = true) (hD : 0 < D) {x : ℝ}
    (hx : x ∈ Set.Icc ((c : ℝ) / D) ((c + h) / D)) : 0 < upEval a x := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set w : ℝ := D * x - c with hwdef
  have hx1 : (c : ℝ) ≤ D * x := by have := hx.1; rw [div_le_iff₀ hD'] at this; linarith
  have hx2 : D * x ≤ (c : ℝ) + h := by have := hx.2; rw [le_div_iff₀ hD'] at this; linarith
  have hw : |w| ≤ h := by rw [abs_le]; constructor <;> linarith
  have := upPosNear_spec hp hw
  rw [upEval_hom c D hD'.ne'] at this
  have e : ((c : ℝ) + w) / D = x := by rw [hwdef]; field_simp; ring
  rw [e] at this
  exact pos_of_mul_pos_right this (by positivity)

theorem posRun_spec {a : UP} {h D : Int} (hD : 0 < D) (k : Nat) :
    ∀ {c : Int}, posRun a c h D k = true →
      ∀ x ∈ Set.Icc ((c : ℝ) / D) ((c + k * h) / D), 0 < upEval a x := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  induction k with
  | zero =>
    intro c hp x hx
    exact posStep_spec hp hD (by simpa using hx)
  | succ k ih =>
    intro c hp x hx
    simp only [posRun, Bool.and_eq_true] at hp
    by_cases hxs : x ≤ ((c : ℝ) + h) / D
    · exact posStep_spec hp.1 hD ⟨hx.1, hxs⟩
    · refine ih hp.2 x ⟨?_, ?_⟩
      · push_cast; linarith
      · have := hx.2; push_cast at this ⊢
        calc x ≤ (↑c + (↑k + 1) * ↑h) / ↑D := this
          _ = (↑c + ↑h + ↑k * ↑h) / ↑D := by ring

/-! ## Uniqueness and existence of the root -/

theorem uniqOk_spec {f : UP} {c h D : Int} {k : Nat} (hu : uniqOk f c h D k = true) (hD : 0 < D) :
    StrictMonoOn (upEval f) (Set.Icc ((c : ℝ) / D) ((c + k * h) / D)) ∨
    StrictAntiOn (upEval f) (Set.Icc ((c : ℝ) / D) ((c + k * h) / D)) := by
  simp only [uniqOk, Bool.or_eq_true] at hu
  have hcont : ContinuousOn (upEval f) (Set.Icc ((c : ℝ) / D) ((c + k * h) / D)) :=
    (continuous_upEval f).continuousOn
  rcases hu with hu | hu
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_upEval f x).deriv]
    exact posRun_spec hD k hu x (Set.Ioo_subset_Icc_self hx)
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_upEval f x).deriv]
    have := posRun_spec hD k hu x (Set.Ioo_subset_Icc_self hx)
    rw [upEval_neg] at this
    linarith

/-- **At most one root** of `f` in `[c/D, (c + k h)/D]` (design M1). -/
theorem root_unique_of_uniqOk {f : UP} {c h D : Int} {k : Nat} (hu : uniqOk f c h D k = true)
    (hD : 0 < D) {s t : ℝ}
    (hs : s ∈ Set.Icc ((c : ℝ) / D) ((c + k * h) / D)) (ht : t ∈ Set.Icc ((c : ℝ) / D) ((c + k * h) / D))
    (h0 : upEval f s = 0) (h1 : upEval f t = 0) : s = t := by
  rcases uniqOk_spec hu hD with hm | hm
  · exact hm.injOn hs ht (h0.trans h1.symm)
  · exact hm.injOn hs ht (h0.trans h1.symm)

theorem upHead_hom (c D : Int) (hD : (D : ℝ) ≠ 0) (f : UP) :
    (upHead (upHom c D f) : ℝ) = (D : ℝ) ^ f.length * upEval f (c / D) := by
  rw [← upEval_zero_head, upEval_hom c D hD, add_zero]

/-- **A root exists** in `[lo/D, hi/D]` when the signs at the ends differ (IVT). -/
theorem root_exists_of_rootOk {f : UP} {lo hi D : Int} (hr : rootOk f lo hi D = true) :
    ∃ x ∈ Set.Icc ((lo : ℝ) / D) ((hi : ℝ) / D), upEval f x = 0 := by
  simp only [rootOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hD, hlh⟩, hs⟩ := hr
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hab : (lo : ℝ) / D ≤ (hi : ℝ) / D := by
    apply div_le_div_of_nonneg_right _ hD'.le; exact_mod_cast hlh
  have hpow : (0 : ℝ) < (D : ℝ) ^ f.length := by positivity
  have elo := upHead_hom lo D hD'.ne' f
  have ehi := upHead_hom hi D hD'.ne' f
  have hcont := (continuous_upEval f).continuousOn (s := Set.Icc ((lo : ℝ) / D) ((hi : ℝ) / D))
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 : upEval f (lo / D) ≤ 0 := by
      have : (upHead (upHom lo D f) : ℝ) ≤ 0 := by exact_mod_cast h1
      rw [elo] at this; nlinarith [this, hpow]
    have a2 : 0 ≤ upEval f (hi / D) := by
      have : (0 : ℝ) ≤ upHead (upHom hi D f) := by exact_mod_cast h2
      rw [ehi] at this; nlinarith [this, hpow]
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont ⟨a1, a2⟩
    exact ⟨x, hx, hfx⟩
  · have a1 : 0 ≤ upEval f (lo / D) := by
      have : (0 : ℝ) ≤ upHead (upHom lo D f) := by exact_mod_cast h1
      rw [elo] at this; nlinarith [this, hpow]
    have a2 : upEval f (hi / D) ≤ 0 := by
      have : (upHead (upHom hi D f) : ℝ) ≤ 0 := by exact_mod_cast h2
      rw [ehi] at this; nlinarith [this, hpow]
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hcont ⟨a2, a1⟩
    exact ⟨x, hx, hfx⟩

/-! ## Reduction modulo `f` (only `f(γ) = 0` is used) -/

theorem upEval_dropLast_of_zero {a : UP} (h : a.getLastD 0 = 0) (t : ℝ) : upEval a.dropLast t = upEval a t := by
  rcases List.eq_nil_or_concat a with rfl | ⟨b, y, rfl⟩
  · rfl
  · have hy : y = 0 := by simpa using h
    subst hy
    rw [List.concat_eq_append, List.dropLast_concat, upEval_append]
    simp

theorem upEval_subTop {f : UP} {γ : ℝ} (hf : upEval f γ = 0) (a : UP) : upEval (upSubTop f a) γ = upEval a γ := by
  unfold upSubTop
  dsimp only
  split_ifs with h1 h2
  · rfl
  · rw [upEval_dropLast_of_zero (by simpa using h2), upEval_add, upEval_append, upEval_replicate_zero,
      upEval_smul, hf]; ring
  · rw [upEval_add, upEval_append, upEval_replicate_zero, upEval_smul, hf]; ring

theorem upEval_modMonic {f : UP} {γ : ℝ} (hf : upEval f γ = 0) (a : UP) :
    upEval (upModMonic f a) γ = upEval a γ := by
  unfold upModMonic
  generalize List.range a.length = l
  induction l generalizing a with
  | nil => rfl
  | cons _ l ih => simp only [List.foldl_cons]; rw [ih, upEval_subTop hf]

theorem upEval_pad (d : Nat) (a : UP) (t : ℝ) : upEval (upPad d a) t = upEval a t := by
  simp [upPad, upEval_append, upEval_replicate_zero]

/-- The product in `ℤ[x]/(f)` is the product of the values at any root `γ` of `f`. -/
theorem upEval_kMul {f : UP} {γ : ℝ} (hf : upEval f γ = 0) (a b : UP) :
    upEval (kMul f a b) γ = upEval a γ * upEval b γ := by
  rw [kMul, upEval_pad, upEval_modMonic hf, upEval_mul]

/-- A zero list has value `0`. -/
theorem upEval_of_isZero {a : UP} (h : upIsZero a = true) (t : ℝ) : upEval a t = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [upIsZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h ih
    simp [h.1, ih h.2]

end PackLean.A12
