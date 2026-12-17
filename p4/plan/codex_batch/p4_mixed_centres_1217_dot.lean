import p4_simplex_center_theorem_1217_astra
import p4_packing_inballs_1217_astra

namespace P4MixedCentres
open scoped InnerProductSpace
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Heterogeneous pieces with equal guaranteed inballs obey exactly the same
threshold and equality-centre classification. No convexity or congruence. -/
theorem mixed_simplex_inball_packing {d n : ℕ} {a r : ℝ}
    (hd : 2 ≤ d) (hn : d+1 < n) (hr : 0 < r)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    (K : Fin n → Set (Vec d)) (z : Fin n → Vec d)
    (g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d)
    (hin : ∀ i, Metric.closedBall (z i) r ⊆ K i)
    (hfit : ∀ i, g i '' K i ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K i)) (interior (g j '' K j))) :
    r+(2*r)/(d:ℝ) ≤ a ∧ (a=r+(2*r)/(d:ℝ) → n=d+2 ∧
      Set.range (fun i => g i (z i)) = insert 0 (Set.range (fun j => (2*r) • v j))) := by
  let ball := Metric.closedBall (0 : Vec d) r
  let h := fun i => AffineIsometryEquiv.vaddConst ℝ (g i (z i))
  have hz (i : Fin n) : h i 0 = g i (z i) := by simp [h, AffineIsometryEquiv.coe_vaddConst]
  have hc (i : Fin n) : h i '' ball ⊆ g i '' K i := by
    have hh : h i '' ball = Metric.closedBall (g i (z i)) r := by
      simpa only [ball, AffineIsometryEquiv.coe_toIsometryEquiv, hz i] using
        (h i).toIsometryEquiv.image_closedBall (0 : Vec d) r
    rw [hh]
    exact P4PackingInballs.placed_closedBall_subset (hin i) (g i)
  simpa only [hz] using P4SimplexCentre.regular_simplex_inball_packing hd hn hr
    v hv ball 0 h Set.Subset.rfl (fun i => (hc i).trans (hfit i))
    (fun i j hij => (hdis i j hij).mono (interior_mono (hc i)) (interior_mono (hc j)))

#print axioms P4MixedCentres.mixed_simplex_inball_packing
end P4MixedCentres
