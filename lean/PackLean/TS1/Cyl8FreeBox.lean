import PackLean.TS1.CylSide

/-! Coordinate center bounds for an arbitrarily rotated inner cylinder,
and the strict axial conclusion at the proposed equality size. -/
namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable section

def cyl8Width (ρ L a : ℝ) : ℝ := ρ*√(1-a^2)+L/2* |a|

theorem cyl8_free_box {K : Set E3} {ρ L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hin : g '' K ⊆ s • cube) (i : Fin 3) :
    |g 0 i| + cyl8Width ρ L (rotMat g i 2) ≤ s/2 := by
  let R := rotMat g
  let v (e : ℝ) : E3 := WithLp.toLp 2
    ![-(e*(ρ*R i 0/√(R i 0^2+R i 1^2))),
      -(e*(ρ*R i 1/√(R i 0^2+R i 1^2))),-(e*(sg (R i 2)*(L/2)))]
  have hv (e : ℝ) (he : e=1 ∨ e= -1) : v e ∈ K := by
    have he2 : e^2=1 := by rcases he with h | h <;> rw [h] <;> norm_num
    have hae : |e|=1 := by rcases he with h | h <;> rw [h] <;> norm_num
    have hsg : |sg (R i 2)|=1 := by rcases sg_pm (R i 2) with h | h <;> rw [h] <;> norm_num
    apply cyl_pt hcyl (row_mem e he2)
    rw [abs_neg,abs_mul,abs_mul,hae,hsg,abs_of_nonneg (by positivity : 0 ≤ L/2)]
    simp
  have hproj (e : ℝ) : g (v e) i = g 0 i - e*cyl8Width ρ L (R i 2) := by
    rw [motion_apply_coord,Fin.sum_univ_three]
    change R i 0 * (-(e * (ρ * R i 0 / √(R i 0^2 + R i 1^2)))) +
      R i 1 * (-(e * (ρ * R i 1 / √(R i 0^2 + R i 1^2)))) +
      R i 2 * (-(e * (sg (R i 2) * (L/2)))) + g 0 i = _
    rw [row_val (rotMat_row_sq g i)]
    unfold cyl8Width
    ring
  have ha := abs_le_of_mem_smul_cube hs (hin ⟨_,hv 1 (Or.inl rfl),rfl⟩) i
  have hb := abs_le_of_mem_smul_cube hs (hin ⟨_,hv (-1) (Or.inr rfl),rfl⟩) i
  rw [hproj,abs_le] at ha hb
  have hh : |g 0 i| ≤ s/2-cyl8Width ρ L (R i 2) :=
    abs_le.mpr ⟨by linarith [ha.1],by linarith [hb.2]⟩
  linarith

theorem cyl8_dot_box {ρ L H : ℝ} (a b c : Fin 3 → ℝ)
    (h : ∀ i, |c i|+cyl8Width ρ L (a i) ≤ H) :
    |b 0*c 0+b 1*c 1+b 2*c 2| ≤
      |b 0| * (H-cyl8Width ρ L (a 0)) + |b 1| * (H-cyl8Width ρ L (a 1)) +
      |b 2| * (H-cyl8Width ρ L (a 2)) := by
  have h₀ (i : Fin 3) : |b i*c i| ≤ |b i| * (H-cyl8Width ρ L (a i)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [h i]) (abs_nonneg _)
  calc
    _ ≤ |b 0*c 0+b 1*c 1|+|b 2*c 2| := abs_add_le _ _
    _ ≤ (|b 0*c 0|+|b 1*c 1|)+|b 2*c 2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (h₀ 0) (h₀ 1)) (h₀ 2)

theorem cyl8_cap_long {ρ L : ℝ} (hρ : 0 < ρ) (a c : Fin 3 → ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1)
    (hbox : ∀ i, |c i|+cyl8Width ρ L (a i) ≤ (1+1/√2)*ρ) :
    |a 0*c 0+a 1*c 1+a 2*c 2| ≤ (1+1/√2)*ρ-L/2 := by
  let H := (1+1/√2)*ρ
  have h := cyl8_dot_box (H := H) a a c hbox
  have hcap := mul_le_mul_of_nonneg_left (capK_ineq (a 0) (a 1) (a 2) ha) hρ.le
  have e1 : |a 0|^2+|a 1|^2+|a 2|^2=1 := by simpa only [sq_abs] using ha
  have hsum := congrArg (fun x : ℝ => x*(L/2)) e1
  unfold cyl8Width at h
  nlinarith only [h,hcap,hsum]

#print axioms cyl8_free_box
#print axioms cyl8_cap_long

end
end PackLean.TS1
