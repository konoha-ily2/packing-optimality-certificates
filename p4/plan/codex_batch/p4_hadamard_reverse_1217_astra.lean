import p4_hadamard_core_1217_astra
import p4_hadamard_witness_1217_astra
import p4_equal_gram_isometry_1217_astra
import p4_transport_packing_1217_astra
import p4_simplex_walls_1217_astra
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Logic.Equiv.Fin.Basic

/-! P4/LB1 reverse at the threshold, with actual affine isometry
placements. Reflections are allowed. The lower bound is separate. -/

namespace P4HadamardReverse

open scoped BigOperators InnerProductSpace Pointwise
open P4HadamardGeometry (Vec signed signed_unit signed_inner)
open P4HadamardWitness (copyAt center host)
open P4TransportPacking (Packed walls shift)
open P4CrosspolyBody (body)

theorem copyAt_eq_shift {d : ℕ} (c : Vec d) : copyAt c = shift c (body d) := by
  ext x
  constructor
  · intro h
    exact ⟨x-c,h,by abel⟩
  · rintro ⟨y,hy,rfl⟩
    change c + y - c ∈ body d
    have he : c + y - c = y := by abel
    rwa [he]

noncomputable def pose {d : ℕ} (U : Vec d ≃ₗᵢ[ℝ] Vec d) (c : Vec d) : Vec d ≃ᵃⁱ[ℝ] Vec d :=
  U.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (Vec d) c)

theorem pose_image {d : ℕ} (U : Vec d ≃ₗᵢ[ℝ] Vec d) (c : Vec d) (K : Set (Vec d)) :
    pose U c '' K = shift c (U '' K) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨U y, ⟨y,hy,rfl⟩, rfl⟩
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,rfl⟩

theorem pose_zero {d : ℕ} (U : Vec d ≃ₗᵢ[ℝ] Vec d) (c : Vec d) :
    pose U c 0 = c := by
  change c + U 0 = c
  simp

theorem hadamard_affine_witness_centers {d : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    {M : P4HadamardCore.Square d} (hM : M.IsHadamard) :
    ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      Packed (walls (fun j => -v j) (fun _ => 1+2/(d:ℝ))) (fun i => g i '' body d) ∧
      g 0 0 = 0 ∧ ∀ i : Fin (d+1), g i.succ 0 = (2 : ℝ) • v i := by
  let A := P4HadamardCore.normalizedTail M
  obtain ⟨hs,hG⟩ := P4HadamardCore.hadamard_to_sign_rows hM
  have hn (i : Fin (d+1)) : ‖v i‖ = 1 := by
    have hh := hv.1 i
    rw [real_inner_self_eq_norm_sq] at hh
    rcases (show ‖v i‖ = 1 ∨ ‖v i‖ = -1 by simpa using hh) with h | h
    · exact h
    · linarith [norm_nonneg (v i)]
  have hu (i : Fin (d+1)) : ‖signed (A i)‖ = 1 := signed_unit hd (hs i)
  have ho (i j : Fin (d+1)) (hij : i ≠ j) :
      ⟪signed (A i),signed (A j)⟫_ℝ = -1/(d:ℝ) := by
    rw [signed_inner hd, show (∑ k : Fin d, A i k * A j k) = -1 from hG i j hij]
    push_cast
    rfl
  obtain ⟨U,hmatch⟩ :=
    P4EqualGram.exists_ambient_isometry_of_constant_offdiag hu hn ho hv.2
  have ht := P4HadamardWitness.signed_simplex_witness hd A hs hG
  change Packed (host A) (fun j => copyAt (center A j)) at ht
  simp only [copyAt_eq_shift] at ht
  have ht' := P4TransportPacking.transport_to_opposite_vertex_walls U hmatch ht
  let e := finSuccEquiv (d+1)
  let g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d := fun i => pose U (U (center A (e i)))
  have hg (i : Fin (d+2)) :
      g i '' body d = shift (U (center A (e i))) (U '' body d) := pose_image _ _ _
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    change g i '' body d ⊆ _
    rw [hg]
    exact ht'.1 (e i)
  · intro i j hij
    change Disjoint (interior (g i '' body d)) (interior (g j '' body d))
    rw [hg, hg]
    exact ht'.2 (fun h => hij (e.injective h))
  · change pose U (U (center A (e 0))) 0 = 0
    simp [pose_zero, e, center]
  · intro i
    change pose U (U (center A (e i.succ))) 0 = (2 : ℝ) • v i
    simp [pose_zero, e, center, hmatch]

theorem hadamard_pack_at_threshold {d : ℕ} (hd : 0 < d) (v : Fin (d+1) → Vec d)
    (hv : P4SimplexWalls.Gram d v) {M : P4HadamardCore.Square d} (hM : M.IsHadamard) :
    ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      (∀ i, g i '' body d ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ 1+2/(d:ℝ)}) ∧
      (∀ i j, i ≠ j → Disjoint (interior (g i '' body d)) (interior (g j '' body d))) := by
  obtain ⟨g,h,-⟩ := hadamard_affine_witness_centers hd v hv hM
  exact ⟨g,h.1,fun _ _ hij => h.2 hij⟩

theorem threshold_walls_eq_scaled_simplex {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → Vec d} (hv : P4SimplexWalls.Gram d v) :
    walls (fun j => -v j) (fun _ => 1+2/(d:ℝ)) =
      ((d:ℝ)+2) • convexHull ℝ (Set.range v) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < (d:ℝ)+2 := by positivity
  have hrad : ((d:ℝ)+2)/(d:ℝ) = 1+2/(d:ℝ) := by field_simp
  ext x
  rw [P4SimplexWalls.euclidean_mem_scaled_convexHull_iff_walls hd hv hs]
  change (∀ j, ⟪-v j,x⟫_ℝ ≤ 1+2/(d:ℝ)) ↔
    (∀ j, -⟪v j,x⟫_ℝ ≤ ((d:ℝ)+2)/(d:ℝ))
  simp only [inner_neg_left, hrad]

theorem hadamard_pack_in_specified_simplex {d : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    {M : P4HadamardCore.Square d} (hM : M.IsHadamard) :
    ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      Packed (((d:ℝ)+2) • convexHull ℝ (Set.range v)) (fun i => g i '' body d) := by
  obtain ⟨g,h,-⟩ := hadamard_affine_witness_centers hd v hv hM
  rw [← threshold_walls_eq_scaled_simplex hd hv]
  exact ⟨g,h⟩

#print axioms copyAt_eq_shift
#print axioms pose_image
#print axioms pose_zero
#print axioms hadamard_affine_witness_centers
#print axioms hadamard_pack_at_threshold
#print axioms threshold_walls_eq_scaled_simplex
#print axioms hadamard_pack_in_specified_simplex

end P4HadamardReverse
