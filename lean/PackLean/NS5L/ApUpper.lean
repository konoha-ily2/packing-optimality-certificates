import PackLean.NS5L.Anti
import PackLean.NS5L.StackUpper

/-!
# NS5L 段 3：反角柱の上界（軸に沿って 2 個重ねる、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。`ap_horiz`：反角柱の点は、三角形 `k` の面と上下の面から
`cos(kπ/m) y₀ + sin(kπ/m) y₁ ≤ R`（`R = circR m`）。`antiprism_fits_two_stack`：駒の点が `|y₀|, |y₁| ≤ h` なら、
並進 `(0, 0, ∓h/2)` の 2 個は辺 `2h` の立方体に入り、平面 `z = 0` で分かれる（`StackUpper` と同じ形）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open scoped Pointwise

noncomputable section

/-- 三角形 `k` と上下の面から、水平の向き `kπ/m` の座標は `R` 以下。 -/
theorem ap_horiz {m : ℕ} (hm : 3 ≤ m) {y : E3} (hy : y ∈ antiprism m) (k : ℕ) :
    cos (π * k / m) * y 0 + sin (π * k / m) * y 1 ≤ circR m := by
  rw [mem_antiprism_iff (by omega)] at hy
  obtain ⟨h2, hk⟩ := hy
  have hf := hk k
  unfold apF apB at hf
  have hh := antiH_pos hm
  have hC : 0 ≤ circR m - inr m := by linarith [inr_le_circR hm]
  have habs : |(-1 : ℝ) ^ (k + 1) * (circR m - inr m) * y 2| ≤ (circR m - inr m) * (antiH m / 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left h2 hC
  have hσ := neg_abs_le ((-1 : ℝ) ^ (k + 1) * (circR m - inr m) * y 2)
  have : antiH m * (cos (π * k / m) * y 0 + sin (π * k / m) * y 1) ≤ antiH m * circR m := by
    linarith
  exact le_of_mul_le_mul_left this hh

theorem gz_image_ap {m : ℕ} (hm : 3 ≤ m)
    (hxy : ∀ y ∈ antiprism m, |y 0| ≤ antiH m ∧ |y 1| ≤ antiH m) {c : ℝ}
    (hc : |c| ≤ antiH m / 2) : gz c '' antiprism m ⊆ (2 * antiH m) • cube := by
  rintro _ ⟨y, hy, rfl⟩
  have hL := antiH_pos hm
  apply mem_smul_cube (by positivity)
  intro i
  rw [gz_apply]
  obtain ⟨a0, a1⟩ := hxy y hy
  have h2 := hy.1
  fin_cases i
  · simp only [tz]; simpa using (by linarith : |y 0| ≤ 2 * antiH m / 2)
  · simp only [tz]; simpa using (by linarith : |y 1| ≤ 2 * antiH m / 2)
  · simp only [tz]
    simp
    rw [abs_le] at hc h2 ⊢
    constructor <;> linarith [hc.1, hc.2, h2.1, h2.2]

/-- **反角柱の上界：** 駒の点が `|y₀|, |y₁| ≤ h` なら、辺 `2h` の立方体に 2 個入る（並進 `(0, 0, ∓h/2)`）。 -/
theorem antiprism_fits_two_stack {m : ℕ} (hm : 3 ≤ m)
    (hxy : ∀ y ∈ antiprism m, |y 0| ≤ antiH m ∧ |y 1| ≤ antiH m) :
    Fits (antiprism m) cube 2 (2 * antiH m) := by
  have hL := antiH_pos hm
  refine ⟨![gz (-(antiH m / 2)), gz (antiH m / 2)], fun i => ?_, fun i => ?_, fun i i2 hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper (one_mem _) _
  · fin_cases i
    · exact gz_image_ap hm hxy (by rw [abs_neg, abs_of_pos (by positivity)])
    · exact gz_image_ap hm hxy (by rw [abs_of_pos (by positivity)])
  · have hlo : ∀ p ∈ gz (-(antiH m / 2)) '' antiprism m, Polytope.dot e2 p ≤ 0 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.1).2
      simp [tz]; linarith
    have hhi : ∀ p ∈ gz (antiH m / 2) '' antiprism m, 0 ≤ Polytope.dot e2 p := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.1).1
      simp [tz]; linarith
    have hd := UpperG.disjoint_of_plane e2_ne _ _ hlo hhi
    fin_cases i <;> fin_cases i2
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L
