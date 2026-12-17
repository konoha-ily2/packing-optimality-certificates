import p3_cyl8n_odd_physical_stage15t_1217_astra
import p3_cyl8n_even_K_closed_stage15t_1217_astra
import p3_cyl8n_physical_K_four_stage15t_1217_astra

/-! CYL8N 15t final endpoint: the manuscript's full closed W/K table,
exact planar minima, and the physical three-dimensional theorem for
all regular base orders m ≥ 8. -/
namespace P3Cyl8NAllClosed15t
open Real Set Cyl8Planar P3Cyl8NCap15c P3Cyl8NOddScalar15t
open P3Cyl8NRegularLarge15z P3Cyl8NOddExact15t P3Cyl8NEvenClosed15t
open P3Cyl8NEvenArcs15t P3Cyl8NRegularOctuple15z P3Cyl8NRegularFour15t
open P3Cyl8NRegularAll15z PackLean.Formal PackLean.NS5L

/-- The six signed offsets of the paper's table, including the four
odd ones supplied by `oddOffset`. -/
noncomputable def tableAlpha (m : ℕ) : ℝ :=
  if m%8=2 then -(beta m/2) else if m%8=6 then beta m/2 else oddOffset m

/-- The six nominated angles, with the exceptional zero at m=11. -/
noncomputable def tableTilt (m : ℕ) : ℝ :=
  if m%8=2 ∨ m%8=6 then beta m/2 else oddBest m

/-- Literal manuscript formula, including the two residue classes
with shorter formulas and the six-class angle table. -/
noncomputable def closedK (m : ℕ) : ℝ :=
  if m%8=0 then kappa else
  if m%8=4 then 1+eta*radius m else
  first eta (radius m) (tableAlpha m) (tableTilt m)

private theorem table_score_even_eq {m : ℕ} (h : m%8=2 ∨ m%8=6) :
    first eta (radius m) (tableAlpha m) (tableTilt m)=evenClosedK m := by
  have hh := h
  have hη : P3Cyl8NEvenFolded15t.eta=eta := rfl
  rcases h with h|h
  · simp only [first,tableAlpha,tableTilt,ite_eq_left h,ite_eq_left hh,evenClosedK,halfStep,
      evenSign,cos_neg,sin_neg,tan_eq_sin_div_cos,hη]
    ring
  · have hn : m%8≠2 := by omega
    simp only [first,tableAlpha,tableTilt,ite_eq_right hn,ite_eq_left h,ite_eq_left hh,
      evenClosedK,halfStep,evenSign,tan_eq_sin_div_cos,hη]
    ring

/-- Exact least square half-side for two congruent copies of the actual
regular m-gon, with independent planar orientations and translations. -/
theorem regular_closed_K_least {m : ℕ} (hm : 8 ≤ m) :
    P3Cyl8NLower15r.PlanarLeast (base m) (closedK m) := by
  by_cases h0 : m%8=0
  · rw [closedK,ite_eq_left h0]
    exact octuple_planarLeast hm (Nat.dvd_of_mod_eq_zero h0)
  by_cases h4 : m%8=4
  · rw [closedK,ite_eq_right h0,ite_eq_left h4]
    have hM : m=8*(m/8)+4 := by omega
    have H := four_mod_eight_planarLeast (show 3 ≤ m by omega) hM
    rw [cos_pi_div_four,←P3Cyl8NNonagonK15q.eta_eq_sqrt] at H
    exact H
  rw [closedK,ite_eq_right h0,ite_eq_right h4]
  by_cases h26 : m%8=2 ∨ m%8=6
  · rw [table_score_even_eq h26]
    exact (even_planar_closed (by rcases h26 with h | h <;> omega) h26).1
  have hOdd : m%2=1 := by omega
  have hm9 : 9 ≤ m := by omega
  have hn₂ : m%8≠2 := fun h=>h26 (.inl h)
  have hn₆ : m%8≠6 := fun h=>h26 (.inr h)
  simpa only [oddK,tableTilt,tableAlpha,ite_eq_right h26,ite_eq_right hn₂,ite_eq_right hn₆] using
    regular_odd_K_least hm9 hOdd

/-- Independent closed W and K formulas, the latter also with its
common admissibility bound and sharper ceiling outside the nonagon. -/
theorem regular_closed_planar_formulae {m : ℕ} (hm : 8 ≤ m) :
    (IsLeast {w | SingleFits frames (regularWallPolygon m) w} (regularWallW m) ∧
      IsLeast {w | SingleFits properFrames (regularWallPolygon m) w} (regularWallW m)) ∧
    P3Cyl8NLower15r.PlanarLeast (base m) (closedK m) ∧
    (17/10:ℝ) ≤ closedK m ∧ closedK m<1763/1000 ∧ (m≠9 → closedK m<174/100) := by
  have hK := regular_closed_K_least hm
  obtain ⟨K,hK',hlo,hhi,hsharp⟩ := regular_all_planar_bound hm
  have H := hK'.unique hK
  rw [H] at hlo hhi hsharp
  exact ⟨regular_wall_W_all_orders (by omega),hK,hlo,hhi,hsharp⟩

/-- Complete physical regular-prism theorem, at the exact K from the
literal residue table, for every order m ≥ 8.  The minimum edge and
capacity hold with or without allowing each copy to reflect. -/
theorem physical_regular_closed_minimum_and_capacity {m : ℕ} (hm : 8 ≤ m)
    {L : ℝ} (hW : regularWallW m ≤ L / inr m) (hT : L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1) :
    let K := closedK m
    let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
    (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
    (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
      (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  obtain ⟨K,hK,_,_,_,hp⟩ := physical_regular_all_minimum_and_capacity hm
  have he := hK.unique (regular_closed_K_least hm)
  simpa only [he] using hp L hW hT

#print axioms regular_closed_K_least
#print axioms regular_closed_planar_formulae
#print axioms physical_regular_closed_minimum_and_capacity

end P3Cyl8NAllClosed15t

