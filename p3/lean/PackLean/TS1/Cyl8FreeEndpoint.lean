import PackLean.TS1.CylSide

/-! First scalar step toward equality rigidity with arbitrary rotations.
For a cylinder taller than κρ, the radial upper bound loses a nonnegative
term compared to the proof at the clipped height. -/
namespace PackLean.TS1

open Real

noncomputable section

def cyl8RadialExpr (ρ L s a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  s / 2 * (|b0| + |b1| + |b2|) -
    (|b0| * (ρ * √(1 - a0 ^ 2) + L / 2 * |a0|) +
      |b1| * (ρ * √(1 - a1 ^ 2) + L / 2 * |a1|) +
      |b2| * (ρ * √(1 - a2 ^ 2) + L / 2 * |a2|))

theorem cyl8_radial_weak_at_endpoint {ρ a0 a1 a2 b0 b1 b2 : ℝ} (hρ : 0 < ρ)
    (ha : a0^2+a1^2+a2^2=1) (hb : b0^2+b1^2+b2^2=1)
    (hab : a0*b0+a1*b1+a2*b2=0) :
    let H := (1+1/√2)*ρ
    cyl8RadialExpr ρ H (2*H) a0 a1 a2 b0 b1 b2 ≤ ρ := by
  let H := (1+1/√2)*ρ
  change cyl8RadialExpr ρ H (2*H) a0 a1 a2 b0 b1 b2 ≤ ρ
  let B := |b0|+|b1|+|b2|
  have hB : 0 ≤ B := by positivity
  have hH : ρ ≤ H := by
    calc
      ρ = 1*ρ := by simp
      _ ≤ H := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ (1:ℝ)/√2)) hρ.le
  by_contra! hn
  let e := (cyl8RadialExpr ρ H (2*H) a0 a1 a2 b0 b1 b2 - ρ)/(B+1)
  have he : 0 < e := div_pos (by linarith) (by positivity)
  have heq : e*(B+1) = cyl8RadialExpr ρ H (2*H) a0 a1 a2 b0 b1 b2 - ρ := by
    dsimp only [e]
    field_simp
  have h := side_real hρ hH (le_refl H) (s := 2*H-e) (by linarith) ha hb hab
  change cyl8RadialExpr ρ H (2*H-e) a0 a1 a2 b0 b1 b2 < ρ at h
  have hshift : cyl8RadialExpr ρ H (2*H-e) a0 a1 a2 b0 b1 b2 =
      cyl8RadialExpr ρ H (2*H) a0 a1 a2 b0 b1 b2 - e*B/2 := by
    dsimp [cyl8RadialExpr,B]
    ring
  rw [hshift] at h
  nlinarith only [h,heq,he,mul_nonneg he.le hB]

theorem cyl8_radial_loss_long {ρ L a0 a1 a2 b0 b1 b2 : ℝ} (hρ : 0 < ρ)
    (ha : a0^2+a1^2+a2^2=1) (hb : b0^2+b1^2+b2^2=1)
    (hab : a0*b0+a1*b1+a2*b2=0) :
    let H := (1+1/√2)*ρ
    cyl8RadialExpr ρ L (2*H) a0 a1 a2 b0 b1 b2 ≤
      ρ - (L-H)/2*(|a0| * |b0| + |a1| * |b1| + |a2| * |b2|) := by
  let H := (1+1/√2)*ρ
  change cyl8RadialExpr ρ L (2*H) a0 a1 a2 b0 b1 b2 ≤
    ρ - (L-H)/2 * (|a0| * |b0| + |a1| * |b1| + |a2| * |b2|)
  have h := cyl8_radial_weak_at_endpoint hρ ha hb hab
  have he : cyl8RadialExpr ρ L (2*H) a0 a1 a2 b0 b1 b2 =
      cyl8RadialExpr ρ H (2*H) a0 a1 a2 b0 b1 b2 -
        (L-H)/2*(|a0| * |b0| + |a1| * |b1| + |a2| * |b2|) := by
    unfold cyl8RadialExpr
    ring
  rw [he]
  exact sub_le_sub_right h _

/-- A radial supporting direction can attain the radius only if the
cylinder axis is a coordinate axis. -/
theorem cyl8_radial_eq_axis {ρ L a0 a1 a2 b0 b1 b2 : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L)
    (ha : a0^2+a1^2+a2^2=1) (hb : b0^2+b1^2+b2^2=1)
    (hab : a0*b0+a1*b1+a2*b2=0)
    (he : ρ ≤ cyl8RadialExpr ρ L (2*((1+1/√2)*ρ)) a0 a1 a2 b0 b1 b2) :
    (a1=0 ∧ a2=0) ∨ (a0=0 ∧ a2=0) ∨ (a0=0 ∧ a1=0) := by
  let H := (1+1/√2)*ρ
  let B := |b0|+|b1|+|b2|
  let T := |a0| * |b0| + |a1| * |b1| + |a2| * |b2|
  have hT : 0 ≤ T := by positivity
  have hδ : 0 < (L-H)/2 := by dsimp [H]; linarith
  have h := cyl8_radial_loss_long (L := L) hρ ha hb hab
  change cyl8RadialExpr ρ L (2*H) a0 a1 a2 b0 b1 b2 ≤ ρ-(L-H)/2*T at h
  have hT0 : T = 0 := by
    by_contra! hn
    have hpos := mul_pos hδ (lt_of_le_of_ne hT (Ne.symm hn))
    linarith [he.trans h]
  have s0 : |a0| * |b0| = 0 := by
    dsimp [T] at hT0
    nlinarith only [hT0,mul_nonneg (abs_nonneg a0) (abs_nonneg b0),
      mul_nonneg (abs_nonneg a1) (abs_nonneg b1),mul_nonneg (abs_nonneg a2) (abs_nonneg b2)]
  have s1 : |a1| * |b1| = 0 := by
    dsimp [T] at hT0
    nlinarith only [hT0,mul_nonneg (abs_nonneg a0) (abs_nonneg b0),
      mul_nonneg (abs_nonneg a1) (abs_nonneg b1),mul_nonneg (abs_nonneg a2) (abs_nonneg b2)]
  have s2 : |a2| * |b2| = 0 := by
    dsimp [T] at hT0
    nlinarith only [hT0,mul_nonneg (abs_nonneg a0) (abs_nonneg b0),
      mul_nonneg (abs_nonneg a1) (abs_nonneg b1),mul_nonneg (abs_nonneg a2) (abs_nonneg b2)]
  have u0 : a0=0 ∨ b0=0 := by simpa using mul_eq_zero.mp s0
  have u1 : a1=0 ∨ b1=0 := by simpa using mul_eq_zero.mp s1
  have u2 : a2=0 ∨ b2=0 := by simpa using mul_eq_zero.mp s2
  have term (a b : ℝ) (u : a=0 ∨ b=0) :
      |b| * (ρ * √(1-a^2)+L/2* |a|) = ρ* |b| := by
    rcases u with u | u <;> rw [u] <;> simp [mul_comm]
  change ρ ≤ cyl8RadialExpr ρ L (2*H) a0 a1 a2 b0 b1 b2 at he
  unfold cyl8RadialExpr at he
  rw [term a0 b0 u0,term a1 b1 u1,term a2 b2 u2] at he
  have hEB : ρ ≤ (H-ρ)*B := by dsimp [B]; linarith
  have hs2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ √(2:ℝ) := by positivity
  have hs1 : (1:ℝ) < √2 := by nlinarith
  have ht₀ : 0 ≤ H-ρ := by
    have e : H-ρ=ρ/√2 := by dsimp [H]; ring
    rw [e]; positivity
  have ht₁ : H-ρ < ρ := by
    have e : H-ρ=ρ/√2 := by dsimp [H]; ring
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith only [mul_pos hρ (sub_pos.mpr hs1)]
  have hB : 1 < B := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h ht₀
    linarith
  have hb0 : |b0| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b1,sq_nonneg b2]) (by norm_num)
  have hb1 : |b1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b0,sq_nonneg b2]) (by norm_num)
  have hb2 : |b2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b0,sq_nonneg b1]) (by norm_num)
  rcases u0 with a₀ | b₀ <;> rcases u1 with a₁ | b₁ <;> rcases u2 with a₂ | b₂
  · exact Or.inl ⟨a₁,a₂⟩
  · exact Or.inr (Or.inr ⟨a₀,a₁⟩)
  · exact Or.inr (Or.inl ⟨a₀,a₂⟩)
  · simp [B,b₁,b₂] at hB; linarith
  · exact Or.inl ⟨a₁,a₂⟩
  · simp [B,b₀,b₂] at hB; linarith
  · simp [B,b₀,b₁] at hB; linarith
  · simp [B,b₀,b₁,b₂] at hB; linarith

#print axioms cyl8_radial_eq_axis
#print axioms cyl8_radial_loss_long

end
end PackLean.TS1
