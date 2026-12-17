import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import PackLean.Formal.Polytope

/-! A weak separator for convex bodies whose interiors, but not necessarily
    their closures, are disjoint. No compactness or boundedness is needed. -/

namespace PackLean.P4

/-- Hahn–Banach separates the nonempty open interiors. The two weak
    inequalities extend to the whole convex bodies by continuity. -/
theorem weak_separator_functional {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    (hd : Disjoint (interior A) (interior B)) :
    ∃ (f : StrongDual ℝ E) (t : ℝ), f ≠ 0 ∧
      (∀ a ∈ A, f a ≤ t) ∧ (∀ b ∈ B, t ≤ f b) ∧
      (∀ a ∈ interior A, f a < t) ∧ (∀ b ∈ interior B, t < f b) := by
  obtain ⟨f, t, hfa, hfb⟩ :=
    geometric_hahn_banach_open_open hA.interior isOpen_interior
      hB.interior isOpen_interior hd
  refine ⟨f, t, ?_, ?_, ?_, hfa, hfb⟩
  · intro hf
    obtain ⟨a, ha⟩ := hAi
    obtain ⟨b, hb⟩ := hBi
    have ha' : (0 : ℝ) < t := by simpa [hf] using hfa a ha
    have hb' : t < (0 : ℝ) := by simpa [hf] using hfb b hb
    exact (lt_asymm ha') hb'
  · intro a ha
    apply closure_minimal (fun x hx ↦ (hfa x hx).le) (isClosed_Iic.preimage f.continuous)
    rw [hA.closure_interior_eq_closure_of_nonempty_interior hAi]
    exact subset_closure ha
  · intro b hb
    apply closure_minimal (fun x hx ↦ (hfb x hx).le) (isClosed_Ici.preimage f.continuous)
    rw [hB.closure_interior_eq_closure_of_nonempty_interior hBi]
    exact subset_closure hb

/-- The same separator with a unit normal; this works in every finite
    dimension, and in any real Hilbert space. -/
theorem weak_separator_unit_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    (hd : Disjoint (interior A) (interior B)) :
    ∃ (u : E) (t : ℝ), ‖u‖ = 1 ∧
      (∀ a ∈ A, inner ℝ u a ≤ t) ∧ (∀ b ∈ B, t ≤ inner ℝ u b) ∧
      (∀ a ∈ interior A, inner ℝ u a < t) ∧
      (∀ b ∈ interior B, t < inner ℝ u b) := by
  obtain ⟨f, t, hf, hfa, hfb, hfai, hfbi⟩ :=
    weak_separator_functional hA hB hAi hBi hd
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hrep (x : E) : inner ℝ v x = f x :=
    InnerProductSpace.toDual_symm_apply
  have hv : v ≠ 0 := by
    intro hz
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    rw [← hrep x, hz]
    simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hp : 0 < ‖v‖⁻¹ := inv_pos.mpr hn
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ hn.ne']
  have hnormrep (x : E) : inner ℝ u x = ‖v‖⁻¹ * f x := by
    change inner ℝ (‖v‖⁻¹ • v) x = ‖v‖⁻¹ * f x
    rw [real_inner_smul_left, hrep]
  refine ⟨u, ‖v‖⁻¹ * t, hu, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hnormrep]
    exact mul_le_mul_of_nonneg_left (hfa a ha) hp.le
  · intro b hb
    rw [hnormrep]
    exact mul_le_mul_of_nonneg_left (hfb b hb) hp.le
  · intro a ha
    rw [hnormrep]
    exact mul_lt_mul_of_pos_left (hfai a ha) hp
  · intro b hb
    rw [hnormrep]
    exact mul_lt_mul_of_pos_left (hfbi b hb) hp

open PackLean.Formal (E3)
open PackLean.Formal.Polytope (dot)

private theorem dot_eq_real_inner (u x : E3) : dot u x = inner ℝ u x := by
  simp only [dot, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Adapter for the project's coordinates. -/
theorem weak_separator_unit_dot {A B : Set E3}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    (hd : Disjoint (interior A) (interior B)) :
    ∃ (u : E3) (t : ℝ), ‖u‖ = 1 ∧
      (∀ a ∈ A, dot u a ≤ t) ∧ (∀ b ∈ B, t ≤ dot u b) := by
  obtain ⟨u, t, hu, hfa, hfb, _, _⟩ := weak_separator_unit_inner hA hB hAi hBi hd
  exact ⟨u, t, hu, by simpa only [dot_eq_real_inner] using hfa,
                  by simpa only [dot_eq_real_inner] using hfb⟩

#print axioms weak_separator_functional
#print axioms weak_separator_unit_inner
#print axioms weak_separator_unit_dot

end PackLean.P4
