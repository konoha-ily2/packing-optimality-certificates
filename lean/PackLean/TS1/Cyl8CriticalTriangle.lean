import PackLean.NS5L.Pr3Upper
import PackLean.NS5L.Pr5l3PlateauUpper
import PackLean.TS1.Cyl8Upper

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open PackLean.Formal.Polytope (dot)
open scoped Pointwise Matrix
noncomputable section

/-- Exact linear bounds on both 45-degree projected axes of the equilateral base. -/
theorem cyl8_triangle_linear {L : ℝ} {p : E3} (hp : p ∈ prism 3 L) :
    let r := inr 3;
    -2*r ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ (11/4)*r ∧
    -2*r ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ (11/4)*r := by
  dsimp only
  have ⟨hx, hf, hg, _⟩ := Pr3Upper.prism3_faces hp
  rw [← inr3] at hx hf hg
  have hr := inr_pos (m := 3) (by decide)
  have h3 : (√(3:ℝ))^2=3 := sq_sqrt (by norm_num)
  have h3p : 0 ≤ √(3:ℝ) := sqrt_nonneg _
  have h3l : 1 ≤ √(3:ℝ) := by nlinarith
  have h3u : √(3:ℝ) ≤ 7/4 := by nlinarith
  have hp0 : -2 * inr 3 ≤ p 0 := by linarith
  have hyu : p 1 ≤ (7/4)*inr 3 := by
    have z := mul_le_mul_of_nonneg_left hf h3p
    have a := mul_le_mul_of_nonneg_left hx h3p
    have b := mul_le_mul_of_nonneg_right h3u hr.le
    have e := congrArg (fun t : ℝ => t * p 1) h3
    nlinarith only [z,a,b,e]
  have hyl : -p 1 ≤ (7/4)*inr 3 := by
    have z := mul_le_mul_of_nonneg_left hg h3p
    have a := mul_le_mul_of_nonneg_left hx h3p
    have b := mul_le_mul_of_nonneg_right h3u hr.le
    have e := congrArg (fun t : ℝ => t * p 1) h3
    nlinarith only [z,a,b,e]
  have hp1 : -2*inr 3 ≤ p 0 + p 1 := by
    rcases le_total 0 (p 1) with h | h
    · linarith
    · have a := mul_le_mul_of_nonpos_right h3l h
      linarith
  have hp2 : -2*inr 3 ≤ p 0 - p 1 := by
    rcases le_total 0 (p 1) with h | h
    · have a := mul_le_mul_of_nonneg_right h3l h
      linarith
    · linarith
  exact ⟨hp1, by linarith, hp2, by linarith⟩

/-- Two critical-height equilateral triangular prisms: minus 45 degrees in the
  horizontal plane, a common horizontal shift, and opposite vertical shifts. -/
theorem cyl8_critical_prism_two_three :
    let L := (1+1/√2)*inr 3
    Fits (prism 3 L) cube 2 (2*L) := by
  dsimp only
  let r := inr 3
  let c : ℝ := √2/2
  let L := (1+1/√2)*r
  have hr : 0 < r := inr_pos (by decide)
  have hL : 0 < L := by positivity
  have hs : (√(2:ℝ))^2=2 := sq_sqrt (by norm_num)
  have hs0 : 0 < √(2:ℝ) := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hc1 : 7/10 ≤ c := by dsimp [c]; nlinarith
  have hc2 : c ≤ 17/24 := by dsimp [c]; nlinarith
  have hinv : 1/√(2:ℝ) = c := by
    dsimp [c]
    field_simp
    nlinarith only [hs]
  have hbig : (17/10)*r ≤ L := by
    dsimp [L]
    rw [hinv]
    exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  have hcs : c^2+(-c)^2=1 := by dsimp [c]; nlinarith
  let A := Pr5l3Plateau.rz c (-c)
  have hA := Pr5l3Plateau.rz_orth hcs
  have hSO := Pr5l3Plateau.rz_SO hcs
  let g (z : ℝ) : Motion := UpperG.place A hA (WithLp.toLp 2 ![-r/4,r/4,z])
  have happ (z : ℝ) (p : E3) :
      g z p 0 = c*(p 0+p 1)-r/4 ∧
      g z p 1 = -(c*(p 0-p 1)-r/4) ∧
      g z p 2 = p 2+z := by
    simp [g, A, UpperG.place_apply, Pr5l3Plateau.rz, Fin.sum_univ_three]
    constructor <;> ring
  have hbound {v : ℝ} (hlo : -2*r ≤ v) (hhi : v ≤ (11/4)*r) :
      |c*v-r/4| ≤ L := by
    have up := mul_le_mul_of_nonneg_left hhi hc0
    have low := mul_le_mul_of_nonneg_left hlo hc0
    have e := mul_le_mul_of_nonneg_right hc2 hr.le
    apply abs_le.mpr
    constructor <;> nlinarith only [up,low,e,hbig,hr]
  have hwall (z : ℝ) (hz : |z| = L/2) : g z '' prism 3 L ⊆ (2*L) • cube := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨a,b,d,e⟩ := cyl8_triangle_linear hp
    obtain ⟨h0,h1,h2⟩ := happ z p
    apply mem_smul_cube (by positivity)
    intro i
    fin_cases i
    · change |g z p 0| ≤ 2*L/2
      rw [h0]
      exact (hbound a b).trans (by linarith)
    · change |g z p 1| ≤ 2*L/2
      rw [h1,abs_neg]
      exact (hbound d e).trans (by linarith)
    · change |g z p 2| ≤ 2*L/2
      rw [h2]
      exact (abs_add_le _ _).trans (by linarith [hp.2])
  have hneg : ∀ y ∈ g (-L/2) '' prism 3 L, dot e2 y ≤ 0 := by
    rintro _ ⟨p,hp,rfl⟩
    rw [dot_e2,(happ _ _).2.2]
    linarith [(abs_le.mp hp.2).2]
  have hpos : ∀ y ∈ g (L/2) '' prism 3 L, 0 ≤ dot e2 y := by
    rintro _ ⟨p,hp,rfl⟩
    rw [dot_e2,(happ _ _).2.2]
    linarith [(abs_le.mp hp.2).1]
  have hz : |L/2| = L/2 := abs_of_nonneg (by positivity)
  have hdn := UpperG.disjoint_of_plane e2_ne _ _ hneg hpos
  refine ⟨![g (-L/2),g (L/2)], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper hSO _
  · fin_cases i
    · exact hwall _ (by rw [show -L/2 = -(L/2) by ring,abs_neg,hz])
    · exact hwall _ hz
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdn
    · exact hdn.symm
    · exact absurd rfl hij

#print axioms cyl8_critical_prism_two_three
end
end PackLean.TS1

