import PackLean.TS1.Cyl8FreeRigidity

/-! Interior entry along a small ray using exact axial and radial formulas. -/
namespace PackLean.TS1
open Real
noncomputable section

def cyl8Project (a c : Fin 3 → ℝ) (i : Fin 3) : ℝ := c i-cyl8Axial a c*a i

theorem cyl8_project_sq (a c : Fin 3 → ℝ) :
    cyl8Radial a c ^ 2 =
      cyl8Project a c 0^2+cyl8Project a c 1^2+cyl8Project a c 2^2 := by
  dsimp only [cyl8Radial,cyl8Project]
  exact Real.sq_sqrt (by positivity)

theorem cyl8_project_perp (a c : Fin 3 → ℝ) (ha : a 0^2+a 1^2+a 2^2=1) :
    cyl8Axial a (cyl8Project a c) = 0 := by
  simp only [cyl8Axial,cyl8Project]
  linear_combination -(a 0*c 0+a 1*c 1+a 2*c 2)*ha

theorem cyl8_project_ray (a c v : Fin 3 → ℝ) (t : ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1) :
    cyl8Radial a (fun i => c i-t*v i)^2 =
      cyl8Radial a c^2-2*t*cyl8Axial (cyl8Project a c) v+t^2*cyl8Radial a v^2 := by
  rw [cyl8_project_sq,cyl8_project_sq,cyl8_project_sq]
  have h₀ (i : Fin 3) : cyl8Project a (fun j => c j-t*v j) i =
      cyl8Project a c i-t*cyl8Project a v i := by
    simp only [cyl8Axial,cyl8Project]
    ring
  rw [h₀ 0,h₀ 1,h₀ 2]
  have hp := cyl8_project_perp a c ha
  unfold cyl8Axial at hp ⊢
  generalize hu0 : cyl8Project a c 0 = U0 at hp ⊢
  generalize hu1 : cyl8Project a c 1 = U1 at hp ⊢
  generalize hu2 : cyl8Project a c 2 = U2 at hp ⊢
  unfold cyl8Project
  linear_combination 2*t*cyl8Axial a v*hp

/-- Every sufficiently small positive displacement in an inward direction
puts the tested point strictly inside both the side and the ends. -/
theorem cyl8_small_inward {ρ L : ℝ} (a c v : Fin 3 → ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1)
    (hax : |cyl8Axial a c| < L/2) (hr : cyl8Radial a c ^ 2 = ρ^2)
    (hin : 0 < cyl8Axial (cyl8Project a c) v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      |cyl8Axial a (fun i => c i-t*v i)| < L/2 ∧
      cyl8Radial a (fun i => c i-t*v i)^2 < ρ^2 := by
  let U := cyl8Axial a c
  let W := cyl8Axial a v
  let D := cyl8Axial (cyl8Project a c) v
  let E := cyl8Radial a v^2
  let A := (L/2-|U|)/(|W|+1)
  let B := D/(E+1)
  have hA : 0 < A := div_pos (by dsimp [U]; linarith) (by positivity)
  have hD : 0 < D := hin
  have hB : 0 < B := div_pos hD (by positivity)
  refine ⟨min A B,lt_min hA hB,?_⟩
  intro t ht htδ
  have htA : t < A := htδ.trans_le (min_le_left _ _)
  have htB : t < B := htδ.trans_le (min_le_right _ _)
  have ha' := (lt_div_iff₀ (by positivity : 0 < |W|+1)).1 htA
  have hb' := (lt_div_iff₀ (by positivity : 0 < E+1)).1 htB
  have he : cyl8Axial a (fun i => c i-t*v i)=U-t*W := by
    dsimp only [U,W,cyl8Axial]; ring
  constructor
  · rw [he]
    have habs : |U-t*W| ≤ |U|+t* |W| := by
      rw [sub_eq_add_neg]
      calc |U+ -(t*W)| ≤ |U|+|-(t*W)| := abs_add_le _ _
           _ = |U|+t* |W| := by rw [abs_neg,abs_mul,abs_of_pos ht]
    nlinarith only [ha',habs,ht]
  · rw [cyl8_project_ray a c v t ha,hr]
    change ρ^2-2*t*D+t^2*E < ρ^2
    have hx : t*E < D := by nlinarith only [hb',ht]
    have hmul := mul_lt_mul_of_pos_left hx ht
    nlinarith only [hmul,mul_pos ht hD]

#print axioms cyl8_small_inward

end
end PackLean.TS1
