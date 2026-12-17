import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-! P4 Hadamard orientation bridge. Two finite indexed families with equal Gram
matrices are related by an isometry of their spans, and in a common
finite-dimensional ambient inner product space by an ambient isometry.
This file does not assert a positive determinant or any packing geometry. -/

namespace P4EqualGram

open scoped InnerProductSpace

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev coeffMap (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ v

theorem synth_inner {v : ι → E} {w : ι → F} (h : Matrix.gram ℝ v = Matrix.gram ℝ w)
    (c d : ι → ℝ) :
    ⟪coeffMap v c, coeffMap v d⟫_ℝ = ⟪coeffMap w c, coeffMap w d⟫_ℝ := by
  simp only [Fintype.linearCombination_apply, ← Matrix.star_dotProduct_gram_mulVec, h]

theorem synth_ker {v : ι → E} {w : ι → F} (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    (coeffMap v).ker = (coeffMap w).ker := by
  ext c
  simp only [LinearMap.mem_ker]
  have hc := synth_inner h c c
  constructor
  · intro hv
    have hw : ⟪coeffMap w c, coeffMap w c⟫_ℝ =
        0 := hc.symm.trans (by rw [hv, inner_zero_left])
    exact inner_self_eq_zero.mp hw
  · intro hw
    have hv : ⟪coeffMap v c, coeffMap v c⟫_ℝ =
        0 := hc.trans (by rw [hw, inner_zero_left])
    exact inner_self_eq_zero.mp hv

noncomputable def rangeLinearEquiv {v : ι → E} {w : ι → F}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    (coeffMap v).range ≃ₗ[ℝ] (coeffMap w).range :=
  (coeffMap v).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (synth_ker h)).trans (coeffMap w).quotKerEquivRange)

theorem rangeLinearEquiv_apply_synth {v : ι → E} {w : ι → F}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) (c : ι → ℝ) :
    (rangeLinearEquiv h ((coeffMap v).rangeRestrict c) : F) = coeffMap w c := by
  change ((coeffMap w).quotKerEquivRange
    ((Submodule.quotEquivOfEq _ _ (synth_ker h))
      ((coeffMap v).quotKerEquivRange.symm
        ⟨coeffMap v c, LinearMap.mem_range_self _ _⟩)) : F) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  change ((coeffMap w).quotKerEquivRange
    ((Submodule.quotEquivOfEq _ _ (synth_ker h)) (Submodule.Quotient.mk c)) : F) = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]

noncomputable def rangeIsometry {v : ι → E} {w : ι → F}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    (coeffMap v).range ≃ₗᵢ[ℝ] (coeffMap w).range :=
  (rangeLinearEquiv h).isometryOfInner (by
    intro x y
    obtain ⟨cx, hx⟩ := x.property
    obtain ⟨cy, hy⟩ := y.property
    have hx' : (coeffMap v).rangeRestrict cx = x := Subtype.ext hx
    have hy' : (coeffMap v).rangeRestrict cy = y := Subtype.ext hy
    rw [← hx', ← hy']
    change ⟪(rangeLinearEquiv h ((coeffMap v).rangeRestrict cx) : F),
      (rangeLinearEquiv h ((coeffMap v).rangeRestrict cy) : F)⟫_ℝ =
        ⟪coeffMap v cx, coeffMap v cy⟫_ℝ
    rw [rangeLinearEquiv_apply_synth, rangeLinearEquiv_apply_synth]
    exact (synth_inner h cx cy).symm)

theorem rangeIsometry_apply_synth {v : ι → E} {w : ι → F}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) (c : ι → ℝ) :
    (rangeIsometry h ((coeffMap v).rangeRestrict c) : F) = coeffMap w c :=
  rangeLinearEquiv_apply_synth h c

private noncomputable def submoduleIsoOfEq {p q : Submodule ℝ E} (h : p = q) :
    p ≃ₗᵢ[ℝ] q := by
  subst q
  exact LinearIsometryEquiv.refl ℝ p

private theorem submoduleIsoOfEq_coe {p q : Submodule ℝ E} (h : p = q) (x : p) :
    (submoduleIsoOfEq h x : E) = (x : E) := by
  subst q
  rfl

/-- The range of the coefficient map is the span of the family. -/
theorem exists_span_isometry {v : ι → E} {w : ι → F}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    ∃ U : Submodule.span ℝ (Set.range v) ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range w),
      ∀ i, (U ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : F) = w i := by
  classical
  have hv := Fintype.range_linearCombination ℝ v
  have hw := Fintype.range_linearCombination ℝ w
  refine ⟨(submoduleIsoOfEq hv.symm).trans ((rangeIsometry h).trans
    (submoduleIsoOfEq hw)), ?_⟩
  intro i
  let c : ι → ℝ := Pi.single i 1
  have hi : submoduleIsoOfEq hv.symm ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ =
      (coeffMap v).rangeRestrict c := by
    apply Subtype.ext
    rw [submoduleIsoOfEq_coe]
    change v i = coeffMap v c
    simp [c]
  change ((submoduleIsoOfEq hw)
    ((rangeIsometry h) (submoduleIsoOfEq hv.symm ⟨v i, _⟩)) : F) = w i
  rw [submoduleIsoOfEq_coe, hi, rangeIsometry_apply_synth]
  simp [c]

/-- In a common finite-dimensional ambient space, no spanning hypothesis on
either family is needed. The extension on the orthogonal complement is Mathlib's. -/
theorem exists_ambient_isometry [FiniteDimensional ℝ E] {v w : ι → E}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (v i) = w i := by
  classical
  let L : (coeffMap v).range →ₗᵢ[ℝ] E :=
    (coeffMap w).range.subtypeₗᵢ.comp (rangeIsometry h).toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
  intro i
  let c : ι → ℝ := Pi.single i 1
  have hc : coeffMap v c = v i := by simp [c]
  calc
    _ = L.extend (((coeffMap v).rangeRestrict c : (coeffMap v).range) : E) := by
      rw [LinearIsometry.toLinearIsometryEquiv_apply]
      change L.extend (v i) = L.extend (coeffMap v c)
      rw [hc]
    _ = L ((coeffMap v).rangeRestrict c) := LinearIsometry.extend_apply _ _
    _ = coeffMap w c := rangeIsometry_apply_synth h c
    _ = w i := by simp [c]

theorem exists_ambient_isometry_of_inner [FiniteDimensional ℝ E] {v w : ι → E}
    (h : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (v i) = w i :=
  exists_ambient_isometry (Matrix.ext h)

/-- Explicit regular-simplex input: both unit families have the same
off-diagonal inner product. No prior spanning proof is needed. -/
theorem exists_ambient_isometry_of_constant_offdiag [FiniteDimensional ℝ E]
    {v w : ι → E} {t : ℝ} (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (hvo : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = t)
    (hwo : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = t) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (v i) = w i := by
  apply exists_ambient_isometry_of_inner
  intro i j
  by_cases hij : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv, hw]
  · rw [hvo i j hij, hwo i j hij]


#print axioms synth_inner
#print axioms synth_ker
#print axioms rangeLinearEquiv_apply_synth
#print axioms rangeIsometry
#print axioms exists_span_isometry
#print axioms exists_ambient_isometry
#print axioms exists_ambient_isometry_of_inner
#print axioms exists_ambient_isometry_of_constant_offdiag

end P4EqualGram
