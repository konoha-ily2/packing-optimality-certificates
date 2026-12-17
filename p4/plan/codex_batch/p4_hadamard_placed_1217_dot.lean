import p4_hadamard_critical_centers_1217_dot
import p4_packing_inballs_1217_astra

namespace P4CriticalSigns
open scoped BigOperators InnerProductSpace

theorem hadamard_of_placed_critical_centers {d n : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℝ = -1/(d : ℝ))
    (g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d)
    (hcenters : Set.range (fun i => g i 0) = insert 0 (Set.range (fun c => (2 : ℝ) • v c)))
    (hdis : ∀ i j, i ≠ j →
      Disjoint (interior (g i '' P4CrosspolyBody.body d)) (interior (g j '' P4CrosspolyBody.body d))) :
    ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard := by
  classical
  obtain ⟨o, ho⟩ : (0 : Vec d) ∈ Set.range (fun i => g i 0) := by
    rw [hcenters]
    exact Set.mem_insert _ _
  have hvIn (i : Fin (d+1)) : (2 : ℝ) • v i ∈ Set.range (fun k => g k 0) := by
    rw [hcenters]
    exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
  choose k hk using hvIn
  let O := (g o).linearIsometryEquiv
  have hOf (x : Vec d) : g o x = O x := by
    have he := (g o).map_vadd (0 : Vec d) x
    change g o (x + 0) = O x + g o 0 at he
    simpa [ho] using he
  have hO : g o '' P4CrosspolyBody.body d = O '' P4CrosspolyBody.body d := by
    have hh : (g o : Vec d → Vec d) = (O : Vec d → Vec d) := funext hOf
    rw [hh]
  have hneq (i : Fin (d+1)) : o ≠ k i := by
    intro h
    rw [h] at ho
    have he : (0 : Vec d) = (2 : ℝ) • v i := ho.symm.trans (hk i)
    have hn := congrArg norm he
    rw [norm_zero, norm_smul, hv i] at hn
    norm_num at hn
  refine hadamard_of_critical_centers hd v hv hGram O
    (fun i => g (k i) '' P4CrosspolyBody.body d) ?_ ?_ ?_
  · intro i
    exact Convex.affine_image (g (k i)).toAffineEquiv.toAffineMap (P4CrosspolyBody.convex_body d)
  · intro i
    rw [← hk i]
    exact P4PackingInballs.placed_closedBall_subset (P4CrosspolyBody.closedBall_subset d) (g (k i))
  · intro i
    rw [← hO]
    exact hdis o (k i) (hneq i)

#print axioms hadamard_of_placed_critical_centers
end P4CriticalSigns
