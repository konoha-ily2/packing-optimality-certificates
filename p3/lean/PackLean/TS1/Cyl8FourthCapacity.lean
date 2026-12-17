import PackLean.TS1.Cyl8FourthGeometry
import PackLean.TS1.Cyl8FourthPlanar

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L Set
open scoped Pointwise
noncomputable section

/-- At the fourth-regime side length, a family of pieces containing
the fixed cylindrical core has cardinality at most two. -/
theorem cyl8_fourth_capacity_upper {K : Set E3} {ρ L : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hL : ρ ≤ L/2) (hmax : L ≤ cyl8LongThreshold ρ)
    (hcyl : FourthCore K ρ L) (hf : FitsRefl K cube n L) : n ≤ 2 := by
  have hLp : 0 < L := by linarith
  obtain ⟨g, _, hfit, hdis⟩ := hf
  by_contra! hn
  let f : Fin 3 → Fin n := fun i => ⟨i.val, i.isLt.trans_le (by omega)⟩
  have hfinj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun v : Fin n => v.val) h)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨a, ha, _⟩ := cyl8_fourth_common_axis hρ hL hmax hcyl _ _
    (hfit (f 0)) (hfit (f 1))
    (hdis (f 0) (f 1) (fun h => h01 (hfinj h)))
  have haxis (i : Fin 3) : |rotMat (g (f i)) a 2| = 1 := by
    by_cases hi : i = 0
    · simpa [hi] using ha
    obtain ⟨j, hj, hj'⟩ := cyl8_fourth_common_axis hρ hL hmax hcyl _ _
      (hfit (f 0)) (hfit (f i))
      (hdis (f 0) (f i) (fun h => hi (hfinj h).symm))
    have he : j = a := by
      by_contra! hne
      have hz := cyl8_fourth_axis_zero (rotMat_col_sq (g (f 0)) 2) ha hne
      change rotMat (g (f 0)) j 2 = 0 at hz
      rw [hz, abs_zero] at hj
      norm_num at hj
    simpa [he] using hj'
  obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
    fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  let p (i k : Fin 3) := g (f i) 0 k
  have habs (i k : Fin 3) (hk : k ≠ a) : |p i k| ≤ L/2-ρ :=
    (cyl8_fourth_axis_box hLp.le hcyl _ (hfit (f i)) a (haxis i)).2 k hk
  have hspan := cyl8_fourth_centre_span hρ hmax
  have hbounds (k : Fin 3) (hk : k ≠ a) (i j : Fin 3) :
      |p i k / ρ - p j k / ρ| ≤ (15 : ℝ) / 8 := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    apply (div_le_iff₀ hρ).2
    apply abs_le.mpr
    have hi := abs_le.mp (habs i k hk)
    have hj := abs_le.mp (habs j k hk)
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
  refine cyl8_fourth_planar_no_three (fun i => p i b / ρ) (fun i => p i c / ρ)
    (hbounds b hb) (hbounds c hc) ?_
  intro i j hij
  have hsep := cyl8_fourth_project_separated hρ hLp hcyl _ _
    (hfit (f i)) (hfit (f j)) (hdis (f i) (f j) (fun h => hij (hfinj h)))
    a (haxis i) (haxis j)
  change 4 * ρ^2 ≤ ∑ k : Fin 3, if k = a then 0 else (p i k - p j k)^2 at hsep
  have he (d : Fin 3 → ℝ) : (∑ k : Fin 3, if k = a then 0 else (d k)^2) = d b^2 + d c^2 := by
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first
      | exact (hb rfl).elim
      | exact (hc rfl).elim
      | exact (hbc rfl).elim
      | (simp [Fin.sum_univ_three] <;> ring)
  rw [he (fun k => p i k - p j k)] at hsep
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div]
  exact (le_div_iff₀ (by positivity : 0 < ρ^2)).2 hsep

/-- Exact fourth-regime cylinder capacity under rotations alone and
under rotations and reflections. -/
theorem cyl8_fourth_cylinder_capacity {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hL : 2*((1+1/√2)*ρ) ≤ L) (hmax : L ≤ cyl8LongThreshold ρ) :
    (Fits (cyl8Cylinder ρ L) cube n L ↔ n ≤ 2) ∧
    (FitsRefl (cyl8Cylinder ρ L) cube n L ↔ n ≤ 2) := by
  have hLρ : ρ ≤ L/2 := by
    have h : 0 ≤ (1/√2:ℝ)*ρ := by positivity
    nlinarith only [hL, h]
  have hu := cyl8_fourth_capacity_upper hρ hLρ hmax
    (K := cyl8Cylinder ρ L) (n := n) (fun _ a b => ⟨a,b⟩)
  have hf : Fits (cyl8Cylinder ρ L) cube 2 L := (cyl8_cylinder_fourth hρ hL hmax).1.1.2
  exact ⟨⟨fun h => hu h.fitsRefl, fun h => FitsWith.of_le h hf⟩,
    ⟨hu, fun h => Fits.fitsRefl (FitsWith.of_le h hf)⟩⟩

/-- Exact fourth-regime capacity for the regular prisms in the
four-regime theorem. -/
theorem cyl8_fourth_prism_capacity {j n : ℕ} (hj : 0 < j) {L : ℝ}
    (hL : 2*((1+1/√2)*inr (8*j)) ≤ L) (hmax : L ≤ cyl8LongThreshold (inr (8*j))) :
    (Fits (prism (8*j) L) cube n L ↔ n ≤ 2) ∧
    (FitsRefl (prism (8*j) L) cube n L ↔ n ≤ 2) := by
  have hm : 3 ≤ 8*j := by omega
  have hρ := inr_pos hm
  have hLρ : inr (8*j) ≤ L/2 := by
    have h : 0 ≤ (1/√2:ℝ)*inr (8*j) := by positivity
    nlinarith only [hL, h]
  have hu := cyl8_fourth_capacity_upper hρ hLρ hmax (n := n) (prism_cyl hm)
  have hf : Fits (prism (8*j) L) cube 2 L := (cyl8_prism_fourth hj hL hmax).1.1.2
  exact ⟨⟨fun h => hu h.fitsRefl, fun h => FitsWith.of_le h hf⟩,
    ⟨hu, fun h => Fits.fitsRefl (FitsWith.of_le h hf)⟩⟩

#print axioms cyl8_fourth_capacity_upper
#print axioms cyl8_fourth_cylinder_capacity
#print axioms cyl8_fourth_prism_capacity

end
end PackLean.TS1
