import p4_hadamard_placed_1217_dot
import p4_simplex_center_theorem_1217_astra

/-! P4/LB1: geometric lower bound and Hadamard necessity at the threshold.
The piece has inradius 1, so a is the inradius ratio. -/
namespace P4CriticalSigns
open scoped InnerProductSpace

theorem simplex_crosspoly_lower_and_critical_hadamard {d n : ℕ} {a : ℝ}
    (hd : 2 ≤ d) (hn : d+1 < n) (v : Fin (d+1) → Vec d)
    (hv : P4SimplexWalls.Gram d v) (g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d)
    (hfit : ∀ i, g i '' P4CrosspolyBody.body d ⊆ {x | ∀ j, ⟪-v j, x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j →
      Disjoint (interior (g i '' P4CrosspolyBody.body d)) (interior (g j '' P4CrosspolyBody.body d))) :
    1 + 2/(d : ℝ) ≤ a ∧ (a = 1 + 2/(d : ℝ) →
      n = d+2 ∧ ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard) := by
  have hh := P4SimplexCentre.regular_simplex_inball_packing hd hn
    (show (0 : ℝ) < 1 by norm_num) v hv (P4CrosspolyBody.body d) 0 g
    (P4CrosspolyBody.closedBall_subset d) hfit hdis
  constructor
  · simpa using hh.1
  intro he
  obtain ⟨hnE, hcenters⟩ := hh.2 (by simpa using he)
  refine ⟨hnE, hadamard_of_placed_critical_centers (by omega) v ?_ hv.2 g ?_ hdis⟩
  · intro i
    have Hi := hv.1 i
    rw [real_inner_self_eq_norm_sq] at Hi
    nlinarith [norm_nonneg (v i)]
  · simpa using hcenters

#print axioms simplex_crosspoly_lower_and_critical_hadamard
end P4CriticalSigns
