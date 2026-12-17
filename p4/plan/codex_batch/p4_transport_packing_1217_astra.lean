import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith

/-! Rigid transport of a packing to a matched system of wall normals.
The witness for the sign-aligned simplex, the Gram computation and the
existence of an orientation are deliberately separate. -/

namespace P4TransportPacking

open scoped InnerProductSpace

variable {E F ι κ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A closed system of inner-product wall inequalities. -/
def walls (n : ι → E) (a : ι → ℝ) : Set E :=
  {x | ∀ i, ⟪n i, x⟫_ℝ ≤ a i}

/-- Translation of a given piece by its chosen centre. -/
def shift (c : E) (K : Set E) : Set E :=
  (fun x => c + x) '' K

/-- Different pieces may touch; only their topological interiors must be disjoint. -/
def Packed (C : Set E) (K : κ → Set E) : Prop :=
  (∀ j, K j ⊆ C) ∧ Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j)))

theorem wall_image (U : E ≃ₗᵢ[ℝ] F) (n : ι → E) (a : ι → ℝ) :
    U '' walls n a = walls (fun i => U (n i)) a := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro i
    change ⟪U (n i), U x⟫_ℝ ≤ a i
    rw [U.inner_map_map]
    exact hx i
  · intro hy
    refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
    intro i
    calc
      _ = ⟪U (n i), U (U.symm y)⟫_ℝ := (U.inner_map_map _ _).symm
      _ ≤ a i := by
        rw [U.apply_symm_apply]
        exact hy i

theorem shift_image (U : E ≃ₗᵢ[ℝ] F) (c : E) (K : Set E) :
    U '' shift c K = shift (U c) (U '' K) := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨U z, ⟨z, hz, rfl⟩, (U.map_add c z).symm⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨c + z, ⟨z, hz, rfl⟩, U.map_add c z⟩

theorem shift_subset_walls_iff (c : E) (K : Set E) (n : ι → E) (a : ι → ℝ) :
    shift c K ⊆ walls n a ↔
      ∀ i x, x ∈ K → ⟪n i, x⟫_ℝ ≤ a i - ⟪n i, c⟫_ℝ := by
  constructor
  · intro h i x hx
    have hh : ⟪n i, c + x⟫_ℝ ≤ a i := (h ⟨x, hx, rfl⟩) i
    rw [inner_add_right] at hh
    linarith
  · rintro h y ⟨x, hx, rfl⟩ i
    change ⟪n i, c + x⟫_ℝ ≤ a i
    rw [inner_add_right]
    linarith [h i x hx]

theorem image_interior (U : E ≃ₗᵢ[ℝ] F) (K : Set E) :
    U '' interior K = interior (U '' K) := by
  simpa only [LinearIsometryEquiv.coe_toHomeomorph] using U.toHomeomorph.image_interior K

theorem image_interior_disjoint_iff (U : E ≃ₗᵢ[ℝ] F) (A B : Set E) :
    Disjoint (interior (U '' A)) (interior (U '' B)) ↔
      Disjoint (interior A) (interior B) := by
  rw [← image_interior U A, ← image_interior U B]
  exact Set.disjoint_image_iff U.injective

theorem packed_image_iff (U : E ≃ₗᵢ[ℝ] F) (C : Set E) (K : κ → Set E) :
    Packed (U '' C) (fun j => U '' K j) ↔ Packed C K := by
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨fun j => (Set.image_subset_image_iff U.injective).mp (hc j),
      fun i j hij => (image_interior_disjoint_iff U (K i) (K j)).mp (hd hij)⟩
  · rintro ⟨hc, hd⟩
    exact ⟨fun j => (Set.image_subset_image_iff U.injective).mpr (hc j),
      fun i j hij => (image_interior_disjoint_iff U (K i) (K j)).mpr (hd hij)⟩

theorem packed_shifted_walls_iff (U : E ≃ₗᵢ[ℝ] F)
    (n : ι → E) (a : ι → ℝ) (c : κ → E) (K : κ → Set E) :
    Packed (walls (fun i => U (n i)) a) (fun j => shift (U (c j)) (U '' K j)) ↔
      Packed (walls n a) (fun j => shift (c j) (K j)) := by
  have hK : (fun j => shift (U (c j)) (U '' K j)) =
      fun j => U '' shift (c j) (K j) :=
    funext fun j => (shift_image U (c j) (K j)).symm
  rw [← wall_image U n a, hK]
  exact packed_image_iff U _ _

/-- The Gram bridge supplies hN. For simplex walls the normals are the
negated vertex directions, so matching positive vertex directions also
matches these wall normals by linearity. -/
theorem transport_to_matched_walls (U : E ≃ₗᵢ[ℝ] F)
    {n : ι → E} {m : ι → F} (hN : ∀ i, U (n i) = m i)
    {a : ι → ℝ} {c : κ → E} {K : κ → Set E}
    (h : Packed (walls n a) (fun j => shift (c j) (K j))) :
    Packed (walls m a) (fun j => shift (U (c j)) (U '' K j)) := by
  have hh := (packed_shifted_walls_iff U n a c K).mpr h
  rwa [show (fun i => U (n i)) = m from funext hN] at hh

/-- Use the orientation returned by an equal-Gram argument directly on
vertex directions, with the opposite directions as the simplex walls. -/
theorem transport_to_opposite_vertex_walls (U : E ≃ₗᵢ[ℝ] F)
    {v : ι → E} {w : ι → F} (hV : ∀ i, U (v i) = w i)
    {a : ι → ℝ} {c : κ → E} {K : κ → Set E}
    (h : Packed (walls (fun i => -v i) a) (fun j => shift (c j) (K j))) :
    Packed (walls (fun i => -w i) a) (fun j => shift (U (c j)) (U '' K j)) := by
  refine transport_to_matched_walls U (fun i => ?_) h
  change U (-v i) = -w i
  calc
    _ = -U (v i) := U.toLinearEquiv.map_neg (v i)
    _ = _ := by rw [hV]

/-- A shape symmetry can be composed with the orientation without moving
any points of the *image set*. This does not assert a determinant sign. -/
theorem compensate_by_symmetry (U : E ≃ₗᵢ[ℝ] F) (S : E ≃ₗᵢ[ℝ] E)
    {K : Set E} (hS : S '' K = K) :
    (U ∘ S) '' K = U '' K := by
  calc
    _ = U '' (S '' K) := (Set.image_image U S K).symm
    _ = _ := congrArg (fun L : Set E => U '' L) hS

#print axioms wall_image
#print axioms shift_image
#print axioms shift_subset_walls_iff
#print axioms image_interior
#print axioms image_interior_disjoint_iff
#print axioms packed_image_iff
#print axioms packed_shifted_walls_iff
#print axioms transport_to_matched_walls
#print axioms transport_to_opposite_vertex_walls
#print axioms compensate_by_symmetry

end P4TransportPacking
