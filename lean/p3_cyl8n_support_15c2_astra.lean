import p3_cyl8n_cap_15c_astra

/-! Geometric support bridge for the small-tilt cap estimate.
No symmetry of the base is assumed. The lower bound from the planar two-copy
parameter is an explicit hypothesis. -/

open scoped RealInnerProductSpace
open Set

namespace P3Cyl8NSupport15c

section GeneralSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def support (P : Set E) (v : E) : ℝ :=
  sSup ((fun q => inner ℝ v q) '' P)

lemma support_bddAbove {P : Set E} {B : ℝ} (hP : ∀ q∈P, ‖q‖ ≤ B) (v : E) :
    BddAbove ((fun q => inner ℝ v q) '' P) := by
  refine ⟨‖v‖*B,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact le_trans (real_inner_le_norm v q)
    (mul_le_mul_of_nonneg_left (hP q hq) (norm_nonneg _))

theorem inner_le_support {P : Set E} {B : ℝ} (hP : ∀ q∈P, ‖q‖ ≤ B)
    {q : E} (hq : q∈P) (v : E) : inner ℝ v q ≤ support P v :=
  le_csSup (support_bddAbove hP v) ⟨q,hq,rfl⟩

theorem support_le {P : Set E} (hne : P.Nonempty) (v : E) {r : ℝ}
    (h : ∀ q∈P, inner ℝ v q ≤ r) : support P v ≤ r := by
  apply csSup_le (hne.image _)
  rintro _ ⟨q,hq,rfl⟩
  exact h q hq

theorem support_le_radius {P : Set E} {B : ℝ} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ B) (v : E) : support P v ≤ ‖v‖*B := by
  apply support_le hne
  intro q hq
  exact le_trans (real_inner_le_norm v q)
    (mul_le_mul_of_nonneg_left (hP q hq) (norm_nonneg _))

theorem support_le_add_dist {P : Set E} {B : ℝ} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ B) (v w : E) :
    support P v  ≤  support P w + B*‖v-w‖ := by
  apply support_le hne
  intro q hq
  have h1 := inner_le_support hP hq w
  have h2 := le_trans (real_inner_le_norm (v-w) q)
    (mul_le_mul_of_nonneg_left (hP q hq) (norm_nonneg _))
  rw [inner_sub_left] at h2
  rw [mul_comm B]
  linarith only [h1,h2]

theorem support_lipschitz {P : Set E} {B : ℝ} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ B) (v w : E) :
    |support P v-support P w| ≤ B*‖v-w‖ := by
  apply abs_le.mpr
  have h1 := support_le_add_dist hne hP v w
  have h2 := support_le_add_dist hne hP w v
  rw [norm_sub_rev w v] at h2
  constructor <;> linarith only [h1,h2]

theorem support_smul_nonneg {P : Set E} {B : ℝ} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ B) (v : E) {t : ℝ} (ht : 0 ≤ t) :
    support P (t • v) = t*support P v := by
  apply le_antisymm
  · apply support_le hne
    intro q hq
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_support hP hq v) ht
  · rcases eq_or_lt_of_le ht with ht0|ht0
    · subst t
      simp only [zero_smul,zero_mul]
      obtain ⟨q,hq⟩ := hne
      simpa using inner_le_support hP hq (0:E)
    · rw [mul_comm t]
      apply (le_div_iff₀ ht0).mp
      apply support_le hne
      intro q hq
      apply (le_div_iff₀ ht0).mpr
      simpa [real_inner_smul_left,mul_comm] using inner_le_support hP hq (t•v)

theorem norm_le_support_unit_ball {P : Set E} {B : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ B) (hBall : ∀ q : E, ‖q‖ ≤ 1 → q∈P) (v : E) :
    ‖v‖ ≤ support P v := by
  by_cases h : v=0
  · subst v
    simpa using inner_le_support hP (hBall (0:E) (by simp)) (0:E)
  · let w : E := ‖v‖⁻¹ • v
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr h
    have hw : ‖w‖=1 := by
      simp [w,norm_smul,ne_of_gt hv]
    have hwP := hBall w (le_of_eq hw)
    have hIn : inner ℝ v w=‖v‖ := by
      simp only [w,real_inner_smul_right,real_inner_self_eq_norm_mul_norm]
      rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt hv),one_mul]
    rw [← hIn]
    exact inner_le_support hP hwP v

end GeneralSupport

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def coord (i : Fin 2) : E2 := EuclideanSpace.basisFun (Fin 2) ℝ i

/-- Adjoint row of the transverse part of the prism axis chart. -/
noncomputable def transverseRow (x : ℝ) (e : E2) (i : Fin 2) : E2 :=
  coord i - ((1-x)*e i) • e

theorem transverse_support_lower {P : Set E2} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) {x : ℝ} (hx : x ≤ 1)
    {e : E2} (he : ‖e‖=1) (i : Fin 2) (hei : 0 ≤ e i) :
    support P (coord i) - (109/100:ℝ)*(1-x)*e i  ≤  support P (transverseRow x e i) := by
  have h := support_le_add_dist hne hP (coord i) (transverseRow x e i)
  have hn : ‖coord i-transverseRow x e i‖=(1-x)*e i := by
    unfold transverseRow
    rw [sub_sub_cancel,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx) hei)]
  rw [hn] at h
  linarith only [h]

/-- Instantiation of the entire small-tilt scalar support record from the
bounded planar base and its planar two-copy inequality in direction -e. -/
theorem low_tilt_supports_from_planar {P : Set E2} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) {K p x : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 57/100) (hx : x ≤ 1)
    (e : E2) (he : ‖e‖=1) (he0 : 0 ≤ e 0) (he1 : 0 ≤ e 1)
    (hPlan : K*(e 0+e 1)  ≤  support P (-e) +
      e 0 * support P (coord 0) + e 1 * support P (coord 1)) :
    P3Cyl8NCap15c.LowTiltSupports K x (p*e 0) (p*e 1)
      (support P (p • (-e))) (support P (transverseRow x e 0))
      (support P (transverseRow x e 1)) := by
  have heSq : (e 0)^2+(e 1)^2=1 := by
    have h := congrArg (fun a : ℝ => a^2) he
    simpa only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow] using h
  refine ⟨p,e 0,e 1,support P (-e),support P (coord 0),support P (coord 1),
    hp0,hp,he0,he1,heSq,rfl,rfl,support_smul_nonneg hne hP _ hp0,?_,hPlan,?_,?_⟩
  · have h := support_le_radius hne hP (-e)
    simpa only [norm_neg,he,one_mul] using h
  · exact transverse_support_lower hne hP hx he 0 he0
  · exact transverse_support_lower hne hP hx he 1 he1

#print axioms support_lipschitz
#print axioms support_smul_nonneg
#print axioms norm_le_support_unit_ball
#print axioms transverse_support_lower
#print axioms low_tilt_supports_from_planar

end P3Cyl8NSupport15c

