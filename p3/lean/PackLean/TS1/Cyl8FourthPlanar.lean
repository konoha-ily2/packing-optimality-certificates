import Mathlib
import PackLean.AxiomAudit

namespace PackLean.TS1

/-- Three points in a coordinate square of side at most (15/8) cannot
all have mutual distance at least two. The coordinate bounds are stated
pairwise so the location of the square and axis signs do not matter. -/
theorem cyl8_fourth_planar_no_three (x y : Fin 3 → ℝ)
    (hx : ∀ i j, |x i - x j| ≤ (15 : ℝ) / 8)
    (hy : ∀ i j, |y i - y j| ≤ (15 : ℝ) / 8)
    (hsep : ∀ i j, i ≠ j → 4 ≤ (x i - x j)^2 + (y i - y j)^2) : False := by
  have sq_bound {u b : ℝ} (h : |u| ≤ b) : u^2 ≤ b^2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have pair_gap {i j : Fin 3} (h : i ≠ j) :
      (2 : ℝ) / 3 < |x i - x j| ∧ (2 : ℝ) / 3 < |y i - y j| := by
    have hs := hsep i j h
    constructor
    · by_contra! ht
      nlinarith only [sq_bound ht, sq_bound (hy i j), hs]
    · by_contra! ht
      nlinarith only [sq_bound ht, sq_bound (hx i j), hs]
  obtain ⟨i,j,k,hij,hik,hjk,hijx,hjkx⟩ :
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i ≤ x j ∧ x j ≤ x k := by
    rcases le_total (x 0) (x 1) with h01 | h10
    · rcases le_total (x 1) (x 2) with h12 | h21
      · exact ⟨0,1,2,by decide,by decide,by decide,h01,h12⟩
      · rcases le_total (x 0) (x 2) with h02 | h20
        · exact ⟨0,2,1,by decide,by decide,by decide,h02,h21⟩
        · exact ⟨2,0,1,by decide,by decide,by decide,h20,h01⟩
    · rcases le_total (x 0) (x 2) with h02 | h20
      · exact ⟨1,0,2,by decide,by decide,by decide,h10,h02⟩
      · rcases le_total (x 1) (x 2) with h12 | h21
        · exact ⟨1,2,0,by decide,by decide,by decide,h12,h20⟩
        · exact ⟨2,1,0,by decide,by decide,by decide,h21,h10⟩
  have gij := (pair_gap hij).1
  have gjk := (pair_gap hjk).1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hijx)] at gij
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hjkx)] at gjk
  have gik : x k - x i ≤ (15 : ℝ)/8 := (abs_le.mp (hx k i)).2
  have small_ij : |x i - x j| ≤ (29 : ℝ)/24 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hijx)]
    linarith
  have small_jk : |x j - x k| ≤ (29 : ℝ)/24 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hjkx)]
    linarith
  have dyij : (3 : ℝ)/2 < |y i-y j| := by
    by_contra! ht
    nlinarith only [sq_bound ht, sq_bound small_ij, hsep i j hij]
  have dyjk : (3 : ℝ)/2 < |y j-y k| := by
    by_contra! ht
    nlinarith only [sq_bound ht, sq_bound small_jk, hsep j k hjk]
  have endgap := (pair_gap hik).2
  have hbound₁ := abs_le.mp (hy i j)
  have hbound₂ := abs_le.mp (hy j k)
  have hbound₃ := abs_le.mp (hy i k)
  rcases le_total 0 (y i-y j) with hi | hi <;>
    rcases le_total 0 (y j-y k) with hj | hj
  · rw [abs_of_nonneg hi] at dyij
    rw [abs_of_nonneg hj] at dyjk
    linarith [hbound₃.2]
  · rw [abs_of_nonneg hi] at dyij
    rw [abs_of_nonpos hj] at dyjk
    have small : |y i-y k| ≤ (2 : ℝ)/3 := abs_le.mpr
      ⟨by linarith [hbound₂.1], by linarith [hbound₁.2]⟩
    exact (not_lt_of_ge small) endgap
  · rw [abs_of_nonpos hi] at dyij
    rw [abs_of_nonneg hj] at dyjk
    have small : |y i-y k| ≤ (2 : ℝ)/3 := abs_le.mpr
      ⟨by linarith [hbound₁.1], by linarith [hbound₂.2]⟩
    exact (not_lt_of_ge small) endgap
  · rw [abs_of_nonpos hi] at dyij
    rw [abs_of_nonpos hj] at dyjk
    linarith [hbound₃.1]

#assert_std_axioms PackLean.TS1.cyl8_fourth_planar_no_three
#print axioms cyl8_fourth_planar_no_three

end PackLean.TS1

