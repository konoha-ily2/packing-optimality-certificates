import p4_near_central_1217_astra
import p4_near_vertex_1217_astra
import p4_quantitative_budget_1217_dot
import p4_quantitative_contact_bridge_1217_astra
import p4_simplex_hadamard_forward_1217_dot
import p4_simplex_boundary_1217_dot
import p4_crosspoly_feasible_1217_astra

namespace P4QuantitativePacking
open scoped Pointwise InnerProductSpace

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def PackAt {d n : ℕ} (v : Fin (d+1) → Vec d) (a : ℝ)
    (g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d) : Prop :=
  (∀ i, g i '' P4CrosspolyBody.body d ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a}) ∧
  (∀ i j, i ≠ j → Disjoint (interior (g i '' P4CrosspolyBody.body d))
    (interior (g j '' P4CrosspolyBody.body d)))

/-- Every actual placement up to this normalised near-threshold scale yields
a Hadamard matrix. The proof uses one central piece and one for each vertex. -/
theorem hadamard_of_near_pack {d n : ℕ} {e : ℝ} (hd : 2 ≤ d) (hn : d+1 < n)
    (he : 0 ≤ e) (hemax : e ≤ 1/(450*(d:ℝ)^4))
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    (g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d) (hg : PackAt v (1+(2+e)/(d:ℝ)) g) :
    ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard := by
  classical
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith
  have hvn (i : Fin (d+1)) : ‖v i‖ = 1 := by
    have h := hv.1 i
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i)]
  let K := P4CrosspolyBody.body d
  have hin : Metric.closedBall (0 : Vec d) 1 ⊆ K := P4CrosspolyBody.closedBall_subset d
  obtain ⟨hp, hs, c, hc⟩ := P4NearCentral.near_simplex_placement_data hd he hn
    v hv K 0 g hin hg.1 hg.2
  let S := 2 + e
  let δ := e + ‖g c 0‖
  obtain ⟨hδ0, hδMax⟩ := P4QuantitativeBudget.epsilon_margin_450 hdR he hemax (norm_nonneg _) hc
  have hδsmall : 8*δ < 2 := by
    have hh : 1/(100*(d:ℝ)^2) ≤ 1/4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hδlt : δ < 1/4 := hδMax.trans_le hh
    linarith
  have hS : 2 ≤ S := by dsimp [S]; linarith
  obtain ⟨tag, ht, _, _, hbij⟩ := P4NearVertex.regular_simplex_outer_tags hd v hv.1 hv.2
    (fun i => g i 0) c (by linarith : 0 ≤ S) (show S = 2+e from rfl) hp hs hδsmall
  choose k hk using (hbij (by omega)).2
  let X (j : Fin (d+1)) := g (k j).1 0
  have hX (j : Fin (d+1)) : ‖X j - S • v j‖ ≤ 4 * δ := by
    have h := ht (k j)
    rw [hk j] at h
    exact h
  have hXS (j : Fin (d+1)) : ‖X j‖ ≤ S := by
    obtain ⟨x, hx, eq⟩ := Set.mem_smul_set.mp (hp (k j).1)
    obtain ⟨w, hw, hw1, hwx⟩ := P4SimplexCentre.full_hull_weights v hx
    have hxn : ‖x‖ ≤ 1 := by
      rw [← hwx]
      exact P4SimplexBoundary.norm_barycenter_le_one v w (fun i => (hvn i).le) hw hw1
    change ‖g (k j).1 0‖ ≤ S
    rw [← eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ S)]
    simpa using mul_le_mul_of_nonneg_left hxn (by linarith : 0 ≤ S)
  let T := AffineIsometryEquiv.constVAdd ℝ (Vec d) (-g c 0)
  let gg (i : Fin n) := (g i).trans T
  let O := (g c).linearIsometryEquiv
  let A := gg c '' K
  let B (j : Fin (d+1)) := gg (k j).1 '' K
  have hgg (i : Fin n) (x : Vec d) : gg i x = g i x - g c 0 := by
    change -g c 0 + g i x = g i x - g c 0
    abel
  have hO (x : Vec d) : gg c x = O x := by
    have hh := (g c).map_vadd (0 : Vec d) x
    change g c (x + 0) = O x + g c 0 at hh
    rw [add_zero] at hh
    rw [hgg, hh, add_sub_cancel_right]
  have hA : Convex ℝ A := Convex.affine_image (gg c).toAffineEquiv.toAffineMap (P4CrosspolyBody.convex_body d)
  have hB (j : Fin (d+1)) : Convex ℝ (B j) :=
    Convex.affine_image (gg (k j).1).toAffineEquiv.toAffineMap (P4CrosspolyBody.convex_body d)
  have hAb : Metric.closedBall (0 : Vec d) 1 ⊆ A := by
    have hb := P4PackingInballs.placed_closedBall_subset hin (gg c)
    rw [hgg, sub_self] at hb
    exact hb
  have hBb (j : Fin (d+1)) : Metric.closedBall (X j - g c 0) 1 ⊆ B j := by
    have hb := P4PackingInballs.placed_closedBall_subset hin (gg (k j).1)
    rw [hgg] at hb
    exact hb
  have hdis (j : Fin (d+1)) : Disjoint (interior A) (interior (B j)) := by
    have hImg (i : Fin n) : gg i '' K = T '' (g i '' K) := by
      rw [Set.image_image]
      rfl
    have hInt (Q : Set (Vec d)) : T '' interior Q = interior (T '' Q) := by
      simpa only [AffineIsometryEquiv.coe_toHomeomorph] using T.toHomeomorph.image_interior Q
    change Disjoint (interior (gg c '' K)) (interior (gg (k j).1 '' K))
    rw [hImg, hImg, ← hInt, ← hInt]
    exact (Set.disjoint_image_iff T.injective).2 (hg.2 c (k j).1 (Ne.symm (k j).2))
  have hAxis (j : Fin d) : O (EuclideanSpace.single j (Real.sqrt (d : ℝ))) ∈ A :=
    ⟨_, P4CrosspolyBody.positive_axis_mem j, hO _⟩
  have hAxisNeg (j : Fin d) : -O (EuclideanSpace.single j (Real.sqrt (d : ℝ))) ∈ A := by
    let x := EuclideanSpace.single j (Real.sqrt (d : ℝ))
    refine ⟨-x, ?_, (hO (-x)).trans (map_neg O x)⟩
    change P4CrosspolyBody.l1 (-x) ≤ _
    simpa [P4CrosspolyBody.l1] using (show P4CrosspolyBody.l1 x ≤ _ from P4CrosspolyBody.positive_axis_mem j)
  exact PackLean.P4.hadamard_of_near_center_system hd (δ := δ) O v X B hS hvn hv.2
    (by dsimp [δ]; linarith) hδMax hX hXS (by dsimp [S,δ]; linarith) hA hB hAb hBb hdis hAxis hAxisNeg

/-- A slightly stronger cutoff allows a strict bound at the infimum without
assuming that a minimizer is already provided. -/
theorem no_hadamard_strict_gap_of_pack {d n : ℕ} {a : ℝ} (hd : 2 ≤ d) (hn : d+1 < n)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    (hNo : ¬ ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard)
    (g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d) (hg : PackAt v a g) :
    1+2/(d:ℝ)+1/(450*(d:ℝ)^5) < a := by
  by_contra! hh
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hlo := (P4CriticalSigns.simplex_crosspoly_lower_and_critical_hadamard hd hn v hv
    g hg.1 hg.2).1
  let e := (d:ℝ)*(a-1)-2
  obtain ⟨_, he, hemax⟩ := P4QuantitativeBudget.physical_to_normalized_450 hdR hlo hh
  have ha : 1+(2+e)/(d:ℝ)=a := by dsimp [e]; field_simp; ring
  have hnear : PackAt v (1+(2+e)/(d:ℝ)) g := ha.symm ▸ hg
  exact hNo (hadamard_of_near_pack hd hn (e := e) he hemax v hv g hnear)

theorem no_hadamard_strict_inf_gap {d n : ℕ} (hd : 2 ≤ d) (hn : d+1 < n)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    (hNo : ¬ ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard)
    (hNE : {a : ℝ | ∃ g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d, PackAt v a g}.Nonempty) :
    1+2/(d:ℝ)+1/(500*(d:ℝ)^5) <
      sInf {a : ℝ | ∃ g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d, PackAt v a g} := by
  apply P4QuantitativeBudget.inf_gt_gap_500 (by exact_mod_cast (show 0 < d by omega)) _ hNE
  rintro a ⟨g,hg⟩
  exact no_hadamard_strict_gap_of_pack hd hn v hv hNo g hg

theorem no_hadamard_gap_without_feasibility_premise {d n : ℕ}
    (hd : 2 ≤ d) (hn : d+1 < n) (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    (hNo : ¬ ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard) :
    1+2/(d:ℝ)+1/(500*(d:ℝ)^5) <
      sInf {a : ℝ | ∃ g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d, PackAt v a g} := by
  have hd0 : 0 < d := by omega
  have hvn (i : Fin (d+1)) : ‖v i‖ = 1 := by
    have h := hv.1 i
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i)]
  obtain ⟨a,_,g,hfit,hdis⟩ := P4CrosspolyFeasible.exists_crosspoly_placement
    (n := n) hd0 v hvn
  exact no_hadamard_strict_inf_gap hd hn v hv hNo ⟨a,g,hfit,hdis⟩

#print axioms no_hadamard_gap_without_feasibility_premise
#print axioms hadamard_of_near_pack
#print axioms no_hadamard_strict_gap_of_pack
#print axioms no_hadamard_strict_inf_gap

end P4QuantitativePacking
