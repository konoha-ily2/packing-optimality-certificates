import p4_hadamard_geometry_bridge_1217_astra
import p4_crosspoly_body_1217_astra

/-! LB1 normalized signed-family witness: the host is given by its prescribed
walls, and each copy is a translate of the same inradius-one body.
The sign and Gram hypotheses are explicit. No lower bound is claimed here. -/

namespace P4HadamardWitness

open scoped BigOperators InnerProductSpace
open P4HadamardGeometry
open P4CrosspolyBody (body l1)

def copyAt {d : ℕ} (c : Vec d) : Set (Vec d) :=
  {x | x - c ∈ body d}

theorem copyAt_zero (d : ℕ) : copyAt (0 : Vec d) = body d := by
  ext x
  simp [copyAt]

def host {d : ℕ} {ι : Type*} (A : ι → Fin d → ℤ) : Set (Vec d) :=
  {x | ∀ j, ⟪-signed (A j), x⟫_ℝ ≤ 1 + 2/(d : ℝ)}

noncomputable def center {d : ℕ} {ι : Type*} (A : ι → Fin d → ℤ) : Option ι → Vec d
  | none => 0
  | some i => (2 : ℝ) • signed (A i)

theorem signed_body_support {d : ℕ} (hd : 0 < d) {a : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) {x : Vec d} (hx : x ∈ body d) :
    |⟪signed a, x⟫_ℝ| ≤ 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  have hc (j : Fin d) : |(signed a).ofLp j| ≤ (Real.sqrt (d : ℝ))⁻¹ := by
    change |(Real.sqrt (d : ℝ))⁻¹ * (a j : ℝ)| ≤ (Real.sqrt (d : ℝ))⁻¹
    rcases ha j with h | h
    · simp [h, abs_of_pos (inv_pos.mpr hs)]
    · simp [h, abs_of_pos (inv_pos.mpr hs)]
  change (∑ j : Fin d, |x.ofLp j|) ≤ Real.sqrt (d : ℝ) at hx
  calc
    _ ≤ (Real.sqrt (d : ℝ))⁻¹ * ∑ j : Fin d, |x.ofLp j| :=
      inner_abs_of_coordinate_bound hc
    _ ≤ (Real.sqrt (d : ℝ))⁻¹ * Real.sqrt (d : ℝ) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hs)

/-- Central interior lies strictly below the separating level. The proof
moves slightly in the unit normal direction inside an open neighbourhood. -/
theorem signed_body_inner_lt {d : ℕ} (hd : 0 < d) {a : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) {x : Vec d} (hx : x ∈ interior (body d)) :
    ⟪signed a, x⟫_ℝ < 1 := by
  obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp isOpen_interior) x hx
  have hunit := signed_unit hd ha
  have hs : 0 < ε/2 := by linarith
  have hp : x+(ε/2) • signed a ∈ Metric.ball x ε := by
    have heq : x+(ε/2) • signed a-x = (ε/2) • signed a := by abel
    rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, hunit]
    linarith
  have hup := (abs_le.mp (signed_body_support hd ha (interior_subset (hball hp)))).2
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit] at hup
  linarith

theorem central_outer_disjoint {d : ℕ} (hd : 0 < d) {a : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) :
    Disjoint (interior (body d)) (copyAt ((2 : ℝ) • signed a)) := by
  apply Set.disjoint_left.mpr
  intro x hx hz
  have hstrict := signed_body_inner_lt hd ha hx
  have hlow := (abs_le.mp (signed_body_support hd ha hz)).1
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    signed_unit hd ha] at hlow
  linarith

theorem central_contained {d : ℕ} {ι : Type*} (hd : 0 < d) {A : ι → Fin d → ℤ}
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1) :
    body d ⊆ host A := by
  intro x hx j
  have h := (abs_le.mp (signed_body_support hd (hs j) hx)).1
  rw [inner_neg_left]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  linarith [show 0 ≤ (2 : ℝ)/d by positivity]

theorem outer_contained {d : ℕ} {ι : Type*} (hd : 0 < d) {A : ι → Fin d → ℤ}
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hG : ∀ i j, i ≠ j → ∑ k : Fin d, A i k * A j k = -1) (i : ι) :
    copyAt ((2 : ℝ) • signed (A i)) ⊆ host A := by
  intro x hx j
  have hl := (abs_le.mp (signed_body_support hd (hs j) hx)).1
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [inner_sub_right, real_inner_smul_right] at hl
  rw [inner_neg_left]
  by_cases h : j = i
  · subst j
    rw [real_inner_self_eq_norm_sq, signed_unit hd (hs i)] at hl
    linarith [show 0 ≤ (2 : ℝ)/d by positivity]
  · rw [signed_inner hd, hG j i h] at hl
    push_cast at hl
    have hn : 2 * (-1 / (d : ℝ)) = -(2 / (d : ℝ)) := by ring
    rw [hn] at hl
    linarith only [hl]

theorem outer_disjoint {d : ℕ} (hd : 0 < d) {a b : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hG : ∑ j : Fin d, a j * b j = -1) :
    Disjoint (copyAt ((2 : ℝ) • signed a)) (copyAt ((2 : ℝ) • signed b)) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have hgap := signed_outer_points_separated hd ha hb hG hxb hxa
  have hcancel (v : Vec d) : (2 : ℝ) • v + (x - (2 : ℝ) • v) = x := by abel
  rw [hcancel, hcancel] at hgap
  exact lt_irrefl _ hgap

/-- The Option index provides the central copy and d+1 outer copies.
All translations are proper rigid motions (no rotation is needed). -/
theorem signed_simplex_witness {d : ℕ} (hd : 0 < d) (A : Fin (d+1) → Fin d → ℤ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hG : ∀ i j, i ≠ j → ∑ k : Fin d, A i k * A j k = -1) :
    (∀ k, copyAt (center A k) ⊆ host A) ∧
    Pairwise (fun i j : Option (Fin (d+1)) =>
      Disjoint (interior (copyAt (center A i))) (interior (copyAt (center A j)))) := by
  constructor
  · intro k
    cases k with
    | none => simpa only [center, copyAt_zero] using central_contained hd hs
    | some i => exact outer_contained hd hs hG i
  · intro k l hkl
    cases k with
    | none =>
      cases l with
      | none => exact (hkl rfl).elim
      | some j =>
        simpa only [center, copyAt_zero] using
          (central_outer_disjoint hd (hs j)).mono le_rfl interior_subset
    | some i =>
      cases l with
      | none =>
        simpa only [center, copyAt_zero] using
          ((central_outer_disjoint hd (hs i)).mono le_rfl interior_subset).symm
      | some j =>
        have hij : i ≠ j := fun h => hkl (congrArg some h)
        exact (outer_disjoint hd (hs i) (hs j) (hG i j hij)).mono interior_subset interior_subset

#print axioms signed_body_support
#print axioms signed_body_inner_lt
#print axioms central_outer_disjoint
#print axioms central_contained
#print axioms outer_contained
#print axioms outer_disjoint
#print axioms signed_simplex_witness

end P4HadamardWitness
