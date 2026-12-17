import PackLean.TS1.Cyl8Upright

/-! Wall and disk tangencies in an upright placement force side face normals. -/
namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable section

theorem cyl8_active_at_disk {m : ℕ} (hm : 3 ≤ m) {L θ x y z : ℝ} {p : E3}
    (hxy : (p 0-x)^2+(p 1-y)^2 = inr m^2) (hz : |p 2-z| < L/2)
    (hnot : p ∉ interior (cyl8Upright m L θ x y z)) :
    ∃ i : Fin m, p 0-x = inr m * cos (cyl8Angle m θ i) ∧
      p 1-y = inr m * sin (cyl8Angle m θ i) := by
  have hb := (cyl8_upright_disk hm hxy.le hz.le (θ := θ)).1
  have hact : ∃ i : Fin m, cos (cyl8Angle m θ i)*(p 0-x) +
      sin (cyl8Angle m θ i)*(p 1-y) = inr m := by
    by_contra! h
    exact hnot (cyl8_upright_interior (fun i => lt_of_le_of_ne (hb i) (h i)) hz)
  obtain ⟨i,hi⟩ := hact
  refine ⟨i,?_⟩
  set c := cos (cyl8Angle m θ i)
  set s := sin (cyl8Angle m θ i)
  have hu : c^2+s^2 = 1 := cos_sq_add_sin_sq _
  have h₁ := congrArg (fun q : ℝ => inr m^2*q) hu
  have h₂ := congrArg (fun q : ℝ => inr m*q) hi
  have h : (p 0-x-inr m*c)^2+(p 1-y-inr m*s)^2 = 0 := by
    nlinarith only [hxy,h₁,h₂]
  constructor
  · nlinarith [sq_nonneg (p 1-y-inr m*s)]
  · nlinarith [sq_nonneg (p 0-x-inr m*c)]

theorem cyl8_wall_not_interior {K : Set E3} {s : ℝ} (hs : 0 ≤ s) (hbox : K ⊆ s • cube)
    {p : E3} (hp : p 0 = s/2 ∨ p 0 = -(s/2)) : p ∉ interior K := by
  intro hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
  let u : E3 := WithLp.toLp 2 ![(1:ℝ),0,0]
  have hu : u ≠ 0 := by
    intro e
    have eq := congrArg (fun z : E3 => z 0) e
    simp [u] at eq
  have hn := norm_pos_iff.2 hu
  let t := ε/(2*‖u‖)
  have ht : 0 < t := by positivity
  have he : t*‖u‖ = ε/2 := by dsimp [t]; field_simp
  have hnear (a : ℝ) (ha : |a| = t) : p+a • u ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ha,he]
    linarith
  rcases hp with hp | hp
  · have hq := abs_le_of_mem_smul_cube hs (hbox (hnear t (abs_of_pos ht))) 0
    change |p 0+t*1| ≤ s/2 at hq
    linarith [(abs_le.mp hq).2]
  · have hq := abs_le_of_mem_smul_cube hs (hbox (hnear (-t) (by rw [abs_neg,abs_of_pos ht]))) 0
    change |p 0+(-t)*1| ≤ s/2 at hq
    linarith [(abs_le.mp hq).1]

theorem cyl8_wall_face {m : ℕ} (hm : 3 ≤ m) {L θ x y z w σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hx : x = σ*(inr m/√2)) (hz : |w-z| < L/2)
    (hbox : cyl8Upright m L θ x y z ⊆ (2*((1+1/√2)*inr m)) • cube) :
    ∃ i : Fin m, cos (cyl8Angle m θ i) = σ ∧ sin (cyl8Angle m θ i) = 0 := by
  let ρ := inr m
  let s := 2*((1+1/√2)*ρ)
  let p : E3 := WithLp.toLp 2 ![x+σ*ρ,y,w]
  have hρ : 0 < ρ := inr_pos hm
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hwp : p 0 = s/2 ∨ p 0 = -(s/2) := by
    change x+σ*ρ = s/2 ∨ x+σ*ρ = -(s/2)
    have h : s/2 = ρ+ρ/√2 := by dsimp [s]; ring
    change x = σ*(ρ/√2) at hx
    rcases hσ with hσ | hσ
    · left; rw [h,hx,hσ]; ring
    · right; rw [h,hx,hσ]; ring
  have hxy : (p 0-x)^2+(p 1-y)^2 = ρ^2 := by
    change (x+σ*ρ-x)^2+(y-y)^2 = ρ^2
    rcases hσ with hσ | hσ <;> rw [hσ] <;> ring
  obtain ⟨i,i₀,i₁⟩ := cyl8_active_at_disk hm hxy hz (cyl8_wall_not_interior hs hbox hwp)
  change x+σ*ρ-x = ρ*cos (cyl8Angle m θ i) at i₀
  change y-y = ρ*sin (cyl8Angle m θ i) at i₁
  refine ⟨i,?_ ,?_⟩
  · apply (mul_left_cancel₀ hρ.ne')
    linarith
  · apply (mul_left_cancel₀ hρ.ne')
    linarith

theorem cyl8_diagonal_face {m : ℕ} (hm : 3 ≤ m) {L θ x y z w : ℝ}
    (hx : x^2 = (inr m/√2)^2) (hy : y^2 = (inr m/√2)^2)
    (hz : |w-z| < L/2)
    (hnot : (WithLp.toLp 2 ![0,0,w] : E3) ∉ interior (cyl8Upright m L θ x y z)) :
    ∃ i : Fin m, cos (cyl8Angle m θ i)^2 = 1/2 := by
  let p : E3 := WithLp.toLp 2 ![0,0,w]
  let ρ := inr m
  have hρ := inr_pos hm
  have ht : (ρ/√2)^2 = ρ^2/2 := by rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hxy : (p 0-x)^2+(p 1-y)^2 = ρ^2 := by
    change (0-x)^2+(0-y)^2 = ρ^2
    change x^2 = (ρ/√2)^2 at hx
    change y^2 = (ρ/√2)^2 at hy
    rw [ht] at hx hy
    nlinarith only [hx,hy]
  obtain ⟨i,i₀,_⟩ := cyl8_active_at_disk hm hxy hz hnot
  change 0-x = ρ*cos (cyl8Angle m θ i) at i₀
  refine ⟨i,?_⟩
  apply (mul_right_cancel₀ (pow_ne_zero 2 hρ.ne'))
  have e := congrArg (fun q : ℝ => q^2) i₀
  change x^2 = (ρ/√2)^2 at hx
  rw [ht] at hx
  nlinarith only [e,hx]

#print axioms cyl8_wall_face
#print axioms cyl8_diagonal_face

end
end PackLean.TS1
