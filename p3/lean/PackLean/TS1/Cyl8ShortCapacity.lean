import PackLean.TS1.Cyl8ShortPlateau
import PackLean.TS1.Cyl8ShortTilt
import PackLean.TS1.Cyl8ShortLineGeometry
import PackLean.TS1.Cyl8ShortIntervals

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L Set
open PackLean.Formal.Polytope (dot)
open scoped Pointwise
noncomputable section

/-- Vertical stacking of any number of pieces with the stated half-widths. -/
theorem cyl8_short_stack_all {K : Set E3} {ρ L : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hn : (n : ℝ) * L ≤ 2 * ρ)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2) :
    Fits K cube n (2*ρ) := by
  let c (i : Fin n) : ℝ := -ρ+L/2+(i.val:ℝ)*L
  have hc (i : Fin n) : |c i|+L/2 ≤ ρ := by
    have hle : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hmul := mul_le_mul_of_nonneg_right hle hL
    have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hL
    have hh : |c i| ≤ ρ-L/2 := by
      apply abs_le.mpr
      constructor <;> dsimp [c] <;> nlinarith only [hmul, hz, hn]
    linarith
  have hgap {i j : Fin n} (hij : i < j) : c i + L ≤ c j := by
    have hz : (i.val : ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hmul := mul_le_mul_of_nonneg_right hz hL
    dsimp [c]
    nlinarith only [hmul]
  have hpair (a b : ℝ) (hab : a + L ≤ b) :
      Disjoint (interior (gz a '' K)) (interior (gz b '' K)) := by
    apply cyl8_plane_at e2_ne _ _ (a + L/2)
    · rintro _ ⟨p,hp,rfl⟩
      rw [dot_e2, gz_apply]
      change p 2 + a ≤ _
      linarith [(abs_le.mp (hbox p hp).2.2).2]
    · rintro _ ⟨p,hp,rfl⟩
      rw [dot_e2, gz_apply]
      change _ ≤ p 2 + b
      linarith [(abs_le.mp (hbox p hp).2.2).1]
  refine ⟨fun i => gz (c i), fun _ => UpperG.place_proper (one_mem _) _, ?_, ?_⟩
  · intro i _ h
    rcases h with ⟨p,hp,rfl⟩
    obtain ⟨h0,h1,hz⟩ := hbox p hp
    apply mem_smul_cube (by positivity)
    intro j
    rw [gz_apply]
    refine (abs_add_le _ _).trans ?_
    fin_cases j
    · change |p 0| + |(0:ℝ)| ≤ _
      simpa using h0
    · change |p 1| + |(0:ℝ)| ≤ _
      simpa using h1
    · change |p 2| + |c i| ≤ _
      linarith [hc i]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair _ _ (hgap h)
    · exact (hpair _ _ (hgap h)).symm

/-- The short-regime bound for any family of identical pieces containing
the cylindrical core, without a symmetry assumption on the piece. -/
theorem cyl8_short_capacity_upper {K : Set E3} {ρ L : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hr : 2 * (√3 - √2) * ρ ≤ L) (hmax : L ≤ ρ)
    (hcyl : FourthCore K ρ L) (hf : FitsRefl K cube n (2*ρ)) :
    (n : ℝ)*L ≤ 2*ρ := by
  have hp := cyl8_short_pos hρ hr
  obtain ⟨g, _, hfit, hdis⟩ := hf
  obtain ⟨x, hlo, hhi, hd⟩ :=
    cyl8_short_common_line hρ hp hmax hcyl g hfit hdis
      (fun i hn => (cyl8_short_tilt hρ hr hmax hcyl (g i) (hfit i) hn).1)
  exact cyl8_short_intervals hρ hp x hlo hhi hd

theorem cyl8_short_cylinder_capacity {ρ L : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hr : 2 * (√3 - √2) * ρ ≤ L) (hmax : L ≤ ρ) :
    (Fits (cyl8Cylinder ρ L) cube n (2*ρ) ↔ (n:ℝ)*L ≤ 2*ρ) ∧
    (FitsRefl (cyl8Cylinder ρ L) cube n (2*ρ) ↔ (n:ℝ)*L ≤ 2*ρ) := by
  have hu := cyl8_short_capacity_upper hρ hr hmax (K := cyl8Cylinder ρ L) (n := n)
    (fun _ a b => ⟨a,b⟩)
  have hf (h : (n:ℝ)*L ≤ 2*ρ) : Fits (cyl8Cylinder ρ L) cube n (2*ρ) :=
    cyl8_short_stack_all hρ (cyl8_short_pos hρ hr).le h (fun _ => cyl8_cyl_box hρ.le)
  exact ⟨⟨fun h => hu h.fitsRefl, hf⟩, ⟨hu, fun h => (hf h).fitsRefl⟩⟩

theorem cyl8_short_prism4_capacity {j n : ℕ} (hj : 0 < j) {L : ℝ}
    (hr : 2 * (√3 - √2) * inr (4*j) ≤ L) (hmax : L ≤ inr (4*j)) :
    (Fits (prism (4*j) L) cube n (2*inr (4*j)) ↔ (n:ℝ)*L ≤ 2*inr (4*j)) ∧
    (FitsRefl (prism (4*j) L) cube n (2*inr (4*j)) ↔ (n:ℝ)*L ≤ 2*inr (4*j)) := by
  have hm : 3 ≤ 4*j := by omega
  have hρ := inr_pos hm
  have hu := cyl8_short_capacity_upper hρ hr hmax (n := n) (prism_cyl hm)
  have hf (h : (n:ℝ)*L ≤ 2*inr (4*j)) : Fits (prism (4*j) L) cube n (2*inr (4*j)) :=
    cyl8_short_stack_all hρ (cyl8_short_pos hρ hr).le h
      (fun p hp => ⟨(prism4_abs hj hp).1,(prism4_abs hj hp).2,hp.2⟩)
  exact ⟨⟨fun h => hu h.fitsRefl, hf⟩, ⟨hu, fun h => (hf h).fitsRefl⟩⟩

#print axioms cyl8_short_capacity_upper
#print axioms cyl8_short_cylinder_capacity
#print axioms cyl8_short_prism4_capacity
end
end PackLean.TS1
