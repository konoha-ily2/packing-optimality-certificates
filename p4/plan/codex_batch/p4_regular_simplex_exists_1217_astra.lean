import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Explicit existence of the regular-simplex Gram family in each positive
real Euclidean dimension. This uses the hyperplane perpendicular to the
all-ones vector in one higher dimension, not the existence of a
Hadamard matrix. No packing or orientation assertion is made. -/

namespace P4RegularSimplexExists

open scoped InnerProductSpace

abbrev Big (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev Small (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def ones (d : ℕ) : Big d :=
  WithLp.toLp 2 (fun _ => 1)

noncomputable abbrev coordinate (d : ℕ) (i : Fin (d + 1)) : Big d :=
  EuclideanSpace.single i 1

theorem ones_ne_zero (d : ℕ) : ones d ≠ 0 := by
  intro h
  have hc := congrArg (fun x : Big d => x (0 : Fin (d + 1))) h
  norm_num [ones] at hc

theorem ones_inner (d : ℕ) : ⟪ones d, ones d⟫_ℝ = (d : ℝ) + 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp [ones]

theorem coordinate_inner (d : ℕ) (i j : Fin (d + 1)) :
    ⟪coordinate d i, coordinate d j⟫_ℝ = if i = j then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

theorem coordinate_inner_ones (d : ℕ) (i : Fin (d + 1)) :
    ⟪coordinate d i, ones d⟫_ℝ = 1 := by
  simp [EuclideanSpace.inner_single_left, ones]

theorem ones_inner_coordinate (d : ℕ) (i : Fin (d + 1)) :
    ⟪ones d, coordinate d i⟫_ℝ = 1 := by
  rw [real_inner_comm, coordinate_inner_ones]

noncomputable def centered (d : ℕ) (i : Fin (d + 1)) : Big d :=
  coordinate d i - ((d : ℝ) + 1)⁻¹ • ones d

theorem centered_orthogonal (d : ℕ) (i : Fin (d + 1)) :
    centered d i ∈ (ℝ ∙ ones d)ᗮ := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  unfold centered
  rw [inner_sub_right, real_inner_smul_right, ones_inner_coordinate, ones_inner,
    inv_mul_cancel₀ hd, sub_self]

theorem centered_inner (d : ℕ) (i j : Fin (d + 1)) :
    ⟪centered d i, centered d j⟫_ℝ =
      (if i = j then 1 else 0) - ((d : ℝ) + 1)⁻¹ := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  unfold centered
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    coordinate_inner, coordinate_inner_ones, ones_inner_coordinate, ones_inner]
  field_simp
  ring

noncomputable def hyperplaneVertex (d : ℕ) (i : Fin (d + 1)) : (ℝ ∙ ones d)ᗮ :=
  ⟨Real.sqrt (((d : ℝ) + 1) / d) • centered d i,
    Submodule.smul_mem _ _ (centered_orthogonal d i)⟩

theorem hyperplaneVertex_inner {d : ℕ} (hd : 0 < d) (i j : Fin (d + 1)) :
    ⟪hyperplaneVertex d i, hyperplaneVertex d j⟫_ℝ =
      if i = j then 1 else -1 / (d : ℝ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdR
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  change ⟪Real.sqrt (((d : ℝ) + 1) / d) • centered d i,
      Real.sqrt (((d : ℝ) + 1) / d) • centered d j⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, centered_inner, ← mul_assoc, ← pow_two,
    Real.sq_sqrt (by positivity)]
  by_cases h : i = j
  · simp only [h, ite_eq_left]
    field_simp
    ring
  · simp only [h, ite_false]
    field_simp
    ring

noncomputable def vertices (d : ℕ) (i : Fin (d + 1)) : Small d :=
  letI : Fact (Module.finrank ℝ (Big d) = d + 1) := ⟨by simp⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton d (ones_ne_zero d)).repr (hyperplaneVertex d i)

theorem vertices_inner {d : ℕ} (hd : 0 < d) (i j : Fin (d + 1)) :
    ⟪vertices d i, vertices d j⟫_ℝ = if i = j then 1 else -1 / (d : ℝ) := by
  unfold vertices
  rw [LinearIsometryEquiv.inner_map_map]
  exact hyperplaneVertex_inner hd i j

theorem vertices_norm {d : ℕ} (hd : 0 < d) (i : Fin (d + 1)) :
    ‖vertices d i‖ = 1 := by
  have hi := vertices_inner hd i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (vertices d i)]

theorem vertices_offdiag {d : ℕ} (hd : 0 < d) {i j : Fin (d + 1)} (h : i ≠ j) :
    ⟪vertices d i, vertices d j⟫_ℝ = -1 / (d : ℝ) := by
  rw [vertices_inner hd, ite_eq_right h]

theorem exists_unit_regular_gram {d : ℕ} (hd : 0 < d) :
    ∃ v : Fin (d + 1) → Small d, (∀ i, ‖v i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -1 / (d : ℝ)) :=
  ⟨vertices d, vertices_norm hd, fun _ _ => vertices_offdiag hd⟩

#print axioms ones_ne_zero
#print axioms centered_orthogonal
#print axioms centered_inner
#print axioms hyperplaneVertex_inner
#print axioms vertices_inner
#print axioms vertices_norm
#print axioms vertices_offdiag
#print axioms exists_unit_regular_gram

end P4RegularSimplexExists
