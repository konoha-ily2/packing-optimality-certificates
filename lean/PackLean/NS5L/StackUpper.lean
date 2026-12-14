import PackLean.NS5L.Pr5Upper

/-!
# NS5L 段 2：型 M の上界を 1 本に（`4 ∣ m`、軸に沿って 2 個重ねる、2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。`m = 4j` なら側面 `0, j, 2j, 3j` の法線は `(±1, 0)`・`(0, ±1)`
ちょうどなので、駒の座標は `|y₀|, |y₁| ≤ inr m` が三角関数の挟み込みなしで言える。`inr m ≤ L` なら、
並進 `(0, 0, ∓L/2)` で置いた 2 個は辺 `2L` の立方体に入り、平面 `z = 0` で分かれる（`Pr5Upper` と同じ形）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open scoped Pointwise

noncomputable section

theorem ang4 {j : ℕ} (hj : 0 < j) (i : ℕ) :
    2 * π * ((i * j : ℕ) : ℝ) / ((4 * j : ℕ) : ℝ) = i * (π / 2) := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  push_cast
  field_simp
  ring

theorem prism4_face {j : ℕ} (hj : 0 < j) {L : ℝ} {y : E3} (hy : y ∈ prism (4 * j) L) (i : ℕ)
    (hi : i < 4) : cos (i * (π / 2)) * y 0 + sin (i * (π / 2)) * y 1 ≤ inr (4 * j) := by
  have h := hy.1 ⟨i * j, by nlinarith⟩
  simp only at h
  rwa [ang4 hj] at h

theorem prism4_abs {j : ℕ} (hj : 0 < j) {L : ℝ} {y : E3} (hy : y ∈ prism (4 * j) L) :
    |y 0| ≤ inr (4 * j) ∧ |y 1| ≤ inr (4 * j) := by
  have h0 := prism4_face hj hy 0 (by norm_num)
  have h1 := prism4_face hj hy 1 (by norm_num)
  have h2 := prism4_face hj hy 2 (by norm_num)
  have h3 := prism4_face hj hy 3 (by norm_num)
  push_cast at h0 h1 h2 h3
  rw [show (2 : ℝ) * (π / 2) = π by ring] at h2
  rw [show (3 : ℝ) * (π / 2) = π / 2 + π by ring, cos_add_pi, sin_add_pi] at h3
  simp at h0 h1 h2 h3
  exact ⟨abs_le.2 ⟨by linarith, h0⟩, abs_le.2 ⟨by linarith, h1⟩⟩

theorem mem_smul_cube {t : ℝ} (ht : 0 < t) {p : E3} (h : ∀ i, |p i| ≤ t / 2) : p ∈ t • cube := by
  refine Set.mem_smul_set.2 ⟨(1 / t) • p, ?_, ?_⟩
  · rw [cube_eq]
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / t)]
    have := h i
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ht]
    linarith
  · rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]

theorem gz_image_stack {j : ℕ} (hj : 0 < j) {L : ℝ} (hρ : inr (4 * j) ≤ L) {c : ℝ}
    (hc : |c| ≤ L / 2) : gz c '' prism (4 * j) L ⊆ (2 * L) • cube := by
  rintro _ ⟨y, hy, rfl⟩
  have hL : 0 < L := lt_of_lt_of_le (inr_pos (by omega)) hρ
  apply mem_smul_cube (by positivity)
  intro i
  rw [gz_apply]
  obtain ⟨a0, a1⟩ := prism4_abs hj hy
  have h2 := hy.2
  fin_cases i
  · simp only [tz]; simpa using (by linarith : |y 0| ≤ 2 * L / 2)
  · simp only [tz]; simpa using (by linarith : |y 1| ≤ 2 * L / 2)
  · simp only [tz]
    simp
    rw [abs_le] at hc h2 ⊢
    constructor <;> linarith [hc.1, hc.2, h2.1, h2.2]

/-- **型 M の上界：** `m = 4j`・`inr m ≤ L` なら、辺 `2L` の立方体に 2 個入る（並進 `(0, 0, ∓L/2)`）。 -/
theorem prism_fits_two_stack {j : ℕ} (hj : 0 < j) {L : ℝ} (hρ : inr (4 * j) ≤ L) :
    Fits (prism (4 * j) L) cube 2 (2 * L) := by
  have hL : 0 < L := lt_of_lt_of_le (inr_pos (by omega)) hρ
  refine ⟨![gz (-(L / 2)), gz (L / 2)], fun i => ?_, fun i => ?_, fun i i2 hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper (one_mem _) _
  · fin_cases i
    · exact gz_image_stack hj hρ (by rw [abs_neg, abs_of_pos (by positivity)])
    · exact gz_image_stack hj hρ (by rw [abs_of_pos (by positivity)])
  · have hlo : ∀ p ∈ gz (-(L / 2)) '' prism (4 * j) L, Polytope.dot e2 p ≤ 0 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.2).2
      simp [tz]; linarith
    have hhi : ∀ p ∈ gz (L / 2) '' prism (4 * j) L, 0 ≤ Polytope.dot e2 p := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.2).1
      simp [tz]; linarith
    have hd := UpperG.disjoint_of_plane e2_ne _ _ hlo hhi
    fin_cases i <;> fin_cases i2
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L
