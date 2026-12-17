import PackLean.TS1.Cyl8FreePair

/-! Weak origin membership, including the critical height for which
the axial cap can be tight. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

theorem cyl8_weak_center_box {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ ≤ L) (a c : Fin 3 → ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1)
    (hbox : ∀ i, |c i|+cyl8Width ρ L (a i) ≤ (1+1/√2)*ρ) :
    |cyl8Axial a c| ≤ L/2 ∧ cyl8Radial a c ≤ ρ := by
  have hcap := cyl8_cap_long hρ a c ha hbox
  refine ⟨by unfold cyl8Axial; linarith,?_⟩
  let H := (1+1/√2)*ρ
  let u := cyl8Axial a c
  let d (i : Fin 3) := c i-u*a i
  let r := cyl8Radial a c
  have hr0 : 0 ≤ r := by dsimp only [r,cyl8Radial]; positivity
  rcases eq_or_lt_of_le hr0 with hr | hr
  · have hz : r = 0 := hr.symm
    change r ≤ ρ
    rw [hz]
    exact hρ.le
  · have hr₂ : r^2 = d 0^2+d 1^2+d 2^2 := by
      dsimp only [r,cyl8Radial,d,u]
      exact Real.sq_sqrt (by positivity)
    have hperp : a 0*d 0+a 1*d 1+a 2*d 2=0 := by
      dsimp only [d,u,cyl8Axial]
      linear_combination -(a 0*c 0+a 1*c 1+a 2*c 2)*ha
    let b (i : Fin 3) := d i/r
    have hb : b 0^2+b 1^2+b 2^2=1 := by
      dsimp only [b]; field_simp; linarith only [hr₂]
    have hab : a 0*b 0+a 1*b 1+a 2*b 2=0 := by
      dsimp only [b]; field_simp; linear_combination hperp
    have hc (i : Fin 3) : d i+u*a i=c i := by dsimp only [d]; ring
    have hnum : d 0*c 0+d 1*c 1+d 2*c 2=r^2 := by
      conv_lhs => rw [← hc 0,← hc 1,← hc 2]
      linear_combination -hr₂+u*hperp
    have hdot : b 0*c 0+b 1*c 1+b 2*c 2 = r := by
      dsimp only [b]; field_simp; linear_combination hnum
    have hh := cyl8_dot_box a b c hbox
    rw [hdot,abs_of_pos hr] at hh
    have he : |b 0| * (H-cyl8Width ρ L (a 0)) + |b 1| * (H-cyl8Width ρ L (a 1)) +
        |b 2| * (H-cyl8Width ρ L (a 2)) =
        cyl8RadialExpr ρ L (2*H) (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
      unfold cyl8Width cyl8RadialExpr
      ring
    change r ≤ |b 0| * (H-cyl8Width ρ L (a 0)) + |b 1| * (H-cyl8Width ρ L (a 1)) +
        |b 2| * (H-cyl8Width ρ L (a 2)) at hh
    rw [he] at hh
    have hloss := cyl8_radial_loss_long (L := L) hρ ha hb hab
    have hp : 0 ≤ (L-H)/2 := by dsimp [H]; linarith
    have hT : 0 ≤ (|a 0| * |b 0| + |a 1| * |b 1| + |a 2| * |b 2|) := by positivity
    change r ≤ ρ
    linarith [hh.trans hloss,mul_nonneg hp hT]

theorem cyl8_critical_local {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ ≤ L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hfit : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube) :
    let y := g.symm 0
    y 0^2+y 1^2 ≤ ρ^2 ∧ |y 2| ≤ L/2 := by
  let a := fun i => rotMat g i 2
  let c := fun i => g 0 i
  let y := g.symm 0
  change y 0^2+y 1^2 ≤ ρ^2 ∧ |y 2| ≤ L/2
  have hLp : 0 ≤ L := (by positivity : 0 ≤ (1+1/√2)*ρ).trans hL
  have hbox (i : Fin 3) : |c i|+cyl8Width ρ L (a i) ≤ (1+1/√2)*ρ := by
    exact (cyl8_free_box hLp (by positivity) hcyl g hfit i).trans (le_of_eq (by ring))
  obtain ⟨hax,hrad⟩ := cyl8_weak_center_box hρ hL a c (rotMat_col_sq g 2) hbox
  obtain ⟨u,r⟩ := cyl8_inverse_origin_measure g
  change cyl8Axial a c = -y 2 at u
  rw [u,abs_neg] at hax
  change cyl8Radial a c ^ 2 = y 0^2+y 1^2 at r
  refine ⟨?_,hax⟩
  rw [← r]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrad 2

theorem cyl8_critical_origin {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ ≤ L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hfit : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube) :
    (0:E3) ∈ g '' K := by
  obtain ⟨h₁,h₂⟩ := cyl8_critical_local hρ hL hcyl g hfit
  exact ⟨g.symm 0,hcyl _ h₁ h₂,by simp⟩

#print axioms cyl8_critical_origin
end
end PackLean.TS1
