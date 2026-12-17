import PackLean.NS5L.Pent
import PackLean.NS5L.Mirror
import PackLean.Formal.UpperG

/-!
# NS5L 段 1：pr5incub_n02 の上界（正五角柱・高さ 1 を 2 個、軸 z に沿って積む、2026-12-02）

設計 `plan/NS5L_design.md` 7 節の手順 5・11 節。並進 `(0, 0, ∓1/2)` で置いた 2 個は辺 2 の立方体に入り、
平面 `z = 0` で分かれる（`Formal/UpperG.disjoint_of_plane`）。駒の座標の範囲 `|y₀|, |y₁| ≤ 1` は側面の
不等式（`k = 0, 1, 2, 3`）と `cos(2π/5)`・`cos(4π/5)` の値、`sin` の挟み込み（`Pent.lean`）から。
`y₁ ≥ −1` は鏡映 `ψ`（`Mirror.flip_mem_prism`）で `y₁ ≤ 1` に帰着。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- `inr 5 ≤ 0.69`。 -/
theorem inr5_le : inr 5 ≤ (69 : ℝ) / 100 := by
  have h3 : 3 ≤ 5 := by norm_num
  have hs := sin_pi_div_pos h3
  rw [← circR_mul_cos h3, circR]
  have e : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [e] at hs ⊢
  have hsq := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at hsq ⊢
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hge : 5865 / 10000 ≤ sin (π / 5) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- 側面 `k` の不等式を、角を書き直した形で。 -/
theorem prism5_face {y : E3} (hy : y ∈ prism 5 1) (k : Fin 5) :
    cos (2 * π * (k : ℕ) / 5) * y 0 + sin (2 * π * (k : ℕ) / 5) * y 1 ≤ inr 5 := by
  have := hy.1 k
  simpa using this

theorem prism5_y0_le {y : E3} (hy : y ∈ prism 5 1) : y 0 ≤ 69 / 100 := by
  have h := prism5_face hy 0
  simp at h
  linarith [inr5_le]

theorem prism5_y0_ge {y : E3} (hy : y ∈ prism 5 1) : -1 ≤ y 0 := by
  have h2 := prism5_face hy 2
  have h3 := prism5_face hy 3
  simp only [Fin.isValue, Fin.val_two] at h2 h3
  have e3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  rw [e3] at h3
  push_cast at h2 h3
  rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring, cos_4pi5] at h2
  rw [show 2 * π * 3 / 5 = 2 * π - 4 * π / 5 by ring, cos_two_pi_sub, sin_two_pi_sub, cos_4pi5] at h3
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have hr := inr5_le
  by_contra hc
  have hc' : y 0 + 1 < 0 := by linarith
  nlinarith [mul_pos_of_neg_of_neg hc' (show -(1 + √5) / 4 < 0 by linarith)]

theorem prism5_y1_le {y : E3} (hy : y ∈ prism 5 1) : y 1 ≤ 1 := by
  have h1 := prism5_face hy 1
  have h2 := prism5_face hy 2
  simp only [Fin.isValue, Fin.val_one, Fin.val_two] at h1 h2
  push_cast at h1 h2
  rw [show 2 * π * 1 / 5 = 2 * π / 5 by ring, cos_2pi5] at h1
  rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring, cos_4pi5] at h2
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  obtain ⟨a1, a2⟩ := sin_2pi5_bounds
  obtain ⟨b1, b2⟩ := sin_4pi5_bounds
  have hr := inr5_le
  have y0l := prism5_y0_ge hy
  have y0u := prism5_y0_le hy
  by_contra hc
  have hc' : 0 < y 1 - 1 := by linarith
  have p1 := mul_pos hc' (show (0 : ℝ) < 1 by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right a1 (le_of_lt (lt_trans one_pos (by linarith : (1 : ℝ) < y 1))),
    mul_le_mul_of_nonneg_right b1 (le_of_lt (lt_trans one_pos (by linarith : (1 : ℝ) < y 1))),
    mul_nonneg (sub_nonneg.2 l5) (sub_nonneg.2 y0l), mul_nonneg (sub_nonneg.2 u5) (sub_nonneg.2 y0l),
    mul_nonneg (sub_nonneg.2 l5) (sub_nonneg.2 y0u), mul_nonneg (sub_nonneg.2 u5) (sub_nonneg.2 y0u)]

theorem prism5_y1_ge {y : E3} (hy : y ∈ prism 5 1) : -1 ≤ y 1 := by
  have h := prism5_y1_le (flip_mem_prism (by norm_num) hy)
  rw [flipLI_apply] at h
  simp [flipY, Fin.sum_univ_three] at h
  linarith

/-- 軸 `z` の並進 `c`。 -/
def tz (c : ℝ) : E3 := WithLp.toLp 2 ![0, 0, c]

/-- 並進だけの置き方。 -/
def gz (c : ℝ) : Motion := UpperG.place 1 (UpperG.orth_of_SO (one_mem _)) (tz c)

theorem gz_apply (c : ℝ) (x : E3) (i : Fin 3) : gz c x i = x i + tz c i := by
  rw [gz, UpperG.place_apply, PolyLP.mv_one]; rfl

theorem mem_two_cube {p : E3} (h : ∀ i, |p i| ≤ 1) : p ∈ (2 : ℝ) • cube := by
  refine Set.mem_smul_set.2 ⟨(1 / 2 : ℝ) • p, ?_, ?_⟩
  · rw [cube_eq]
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    have := h i
    norm_num
    linarith
  · rw [smul_smul]; norm_num

set_option linter.flexible false in -- simp? の simp only では Fin の場合分けが足りず（試して linarith が失敗）、simp のままにする
theorem gz_image {c : ℝ} (hc : |c| ≤ 1 / 2) : gz c '' prism 5 1 ⊆ (2 : ℝ) • cube := by
  rintro _ ⟨y, hy, rfl⟩
  apply mem_two_cube
  intro i
  rw [gz_apply]
  have h0l := prism5_y0_ge hy
  have h0u := prism5_y0_le hy
  have h1l := prism5_y1_ge hy
  have h1u := prism5_y1_le hy
  have h2 := hy.2
  fin_cases i
  · simp [tz]; rw [abs_le]; constructor <;> linarith
  · simp [tz]; rw [abs_le]; constructor <;> linarith
  · simp [tz]
    rw [abs_le] at hc h2 ⊢
    constructor <;> linarith [hc.1, hc.2, h2.1, h2.2]

/-- 法線 `e₂`。 -/
def e2 : E3 := WithLp.toLp 2 ![0, 0, 1]

theorem dot_e2 (p : E3) : Polytope.dot e2 p = p 2 := by
  simp [Polytope.dot, e2, Fin.sum_univ_three]

theorem e2_ne : e2 ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 2) h
  simp [e2] at this

/-- **上界：** 辺 2 の立方体に 2 個入る（並進 `(0, 0, ∓1/2)`）。 -/
theorem pr5_fits_two : Fits (prism 5 1) cube 2 2 := by
  refine ⟨![gz (-1 / 2), gz (1 / 2)], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper (one_mem _) _
  · fin_cases i
    · exact gz_image (by norm_num [abs_le])
    · exact gz_image (by norm_num [abs_le])
  · have hlo : ∀ p ∈ gz (-1 / 2) '' prism 5 1, Polytope.dot e2 p ≤ 0 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.2).2
      simp [tz]; linarith
    have hhi : ∀ p ∈ gz (1 / 2) '' prism 5 1, 0 ≤ Polytope.dot e2 p := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.2).1
      simp [tz]; linarith
    have hd := UpperG.disjoint_of_plane e2_ne _ _ hlo hhi
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L
