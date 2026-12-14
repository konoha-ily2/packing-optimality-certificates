import PackLean.NS5L.Centre

/-!
# NS5L 段 1：五角柱（pr5）の数の挟み込みと、駒の点の確かめ（2026-12-02）

設計 `plan/NS5L_design.md` 5 節・11 節。箱の木の点（分母 `D` の整数）が駒 `prism 5 1` の中にあることを、
側面の法線 `(cos(2πk/5), sin(2πk/5))` の 1/10000 の挟み込みで確かめる（`pt5Ok`、整数だけ）。

* `sqrt5_bounds`：`2.2360 ≤ √5 ≤ 2.2361`。
* `trig5`：`k = 0, …, 4` で `cl k ≤ 10⁴ cos(2πk/5) ≤ cu k`・`sl k ≤ 10⁴ sin(2πk/5) ≤ su k`。
  値は `cos(π/5) = (1+√5)/4`（Mathlib の `cos_pi_div_five`）から倍角と `2π − x` で。
* `inr5_ge`：`0.68808 ≤ inr 5`。
* `pt5Ok_sound`：`pt5Ok D p = true` なら `p / D ∈ prism 5 1`。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

theorem sqrt5_bounds : (22360 : ℝ) / 10000 ≤ √5 ∧ √5 ≤ 22361 / 10000 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem cos_2pi5 : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  nlinarith [h5]

theorem cos_4pi5 : cos (4 * π / 5) = -(1 + √5) / 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, cos_two_mul, cos_2pi5]
  nlinarith [h5]

theorem sin_2pi5_pos : 0 < sin (2 * π / 5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

theorem sin_4pi5_pos : 0 < sin (4 * π / 5) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

theorem sin_2pi5_bounds : (9510 : ℝ) ≤ 10000 * sin (2 * π / 5) ∧ 10000 * sin (2 * π / 5) ≤ 9511 := by
  have hs := sin_2pi5_pos
  have hsq := sin_sq_add_cos_sq (2 * π / 5)
  rw [cos_2pi5] at hsq
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

theorem sin_4pi5_bounds : (5877 : ℝ) ≤ 10000 * sin (4 * π / 5) ∧ 10000 * sin (4 * π / 5) ≤ 5878 := by
  have hs := sin_4pi5_pos
  have hsq := sin_sq_add_cos_sq (4 * π / 5)
  rw [cos_4pi5] at hsq
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- 法線の挟み込みの表（`10⁴` 倍、下・上）。 -/
def cl5 : Fin 5 → ℤ := ![10000, 3090, -8091, -8091, 3090]
def cu5 : Fin 5 → ℤ := ![10000, 3091, -8090, -8090, 3091]
def sl5 : Fin 5 → ℤ := ![0, 9510, 5877, -5878, -9511]
def su5 : Fin 5 → ℤ := ![0, 9511, 5878, -5877, -9510]

theorem trig5 (k : Fin 5) :
    ((cl5 k : ℝ) ≤ 10000 * cos (2 * π * (k : ℕ) / (5 : ℕ)) ∧
      10000 * cos (2 * π * (k : ℕ) / (5 : ℕ)) ≤ cu5 k) ∧
    ((sl5 k : ℝ) ≤ 10000 * sin (2 * π * (k : ℕ) / (5 : ℕ)) ∧
      10000 * sin (2 * π * (k : ℕ) / (5 : ℕ)) ≤ su5 k) := by
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  obtain ⟨a1, a2⟩ := sin_2pi5_bounds
  obtain ⟨b1, b2⟩ := sin_4pi5_bounds
  fin_cases k
  · simp [cl5, cu5, sl5, su5]
  · simp only [cl5, cu5, sl5, su5]
    norm_num
    rw [show 2 * π / 5 = 2 * π / 5 by ring, cos_2pi5]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp [cl5, cu5, sl5, su5]
    rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring, cos_4pi5]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp [cl5, cu5, sl5, su5]
    rw [show 2 * π * 3 / 5 = 2 * π - 4 * π / 5 by ring, cos_two_pi_sub, sin_two_pi_sub, cos_4pi5]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp [cl5, cu5, sl5, su5]
    rw [show 2 * π * 4 / 5 = 2 * π - 2 * π / 5 by ring, cos_two_pi_sub, sin_two_pi_sub, cos_2pi5]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- `0.68808 ≤ inr 5`（`inr 5 = cos(π/5)/(2 sin(π/5)) ≈ 0.688191`）。 -/
theorem inr5_ge : (68808 : ℝ) / 100000 ≤ inr 5 := by
  have h3 : 3 ≤ 5 := by norm_num
  have hs := sin_pi_div_pos h3
  rw [← circR_mul_cos h3, circR]
  have e : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [e] at hs ⊢
  have hsq := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at hsq ⊢
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hle : sin (π / 5) ≤ 5878 / 10000 := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith

/-- 点 `p / D`（分母 `D` の 3 個の整数）が `prism 5 1` に入ることの整数の検査（法線は `10⁴` 倍の挟み込み、
`ρ` は `0.688` で下から）。 -/
def pt5Ok (D : ℤ) (p : List ℤ) : Bool :=
  decide (∀ k : Fin 5, max (cl5 k * p.getD 0 0) (cu5 k * p.getD 0 0) +
      max (sl5 k * p.getD 1 0) (su5 k * p.getD 1 0) ≤ D * 6880) &&
    decide (2 * p.getD 2 0 ≤ D) && decide (-D ≤ 2 * p.getD 2 0)

theorem mul_le_max_of {c x l u : ℝ} (hl : l ≤ c) (hu : c ≤ u) : c * x ≤ max (l * x) (u * x) := by
  rcases le_total 0 x with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hu h)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hl h)

/-- **点の検査の健全性。** -/
theorem pt5Ok_sound {D : ℤ} (hD : 0 < D) {p : List ℤ} (h : pt5Ok D p = true) :
    ∃ x ∈ prism 5 1, ∀ j : Fin 3, (D : ℝ) * x j = ((p.getD j.val 0 : ℤ) : ℝ) := by
  simp only [pt5Ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hz1⟩, hz2⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨WithLp.toLp 2 (fun j => ((p.getD j.val 0 : ℤ) : ℝ) / D), ⟨fun k => ?_, ?_⟩, fun j => ?_⟩
  · obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := trig5 k
    have hk' := hk k
    have hkR : ((max (cl5 k * p.getD 0 0) (cu5 k * p.getD 0 0) +
        max (sl5 k * p.getD 1 0) (su5 k * p.getD 1 0) : ℤ) : ℝ) ≤ ((D * 6880 : ℤ) : ℝ) := by
      exact_mod_cast hk'
    push_cast at hkR
    have m1 := mul_le_max_of (x := ((p.getD 0 0 : ℤ) : ℝ)) c1 c2
    have m2 := mul_le_max_of (x := ((p.getD 1 0 : ℤ) : ℝ)) s1 s2
    have hr := inr5_ge
    show cos (2 * π * (k : ℕ) / (5 : ℕ)) * (((p.getD 0 0 : ℤ) : ℝ) / D) +
      sin (2 * π * (k : ℕ) / (5 : ℕ)) * (((p.getD 1 0 : ℤ) : ℝ) / D) ≤ inr 5
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hD']
    nlinarith
  · show |((p.getD 2 0 : ℤ) : ℝ) / D| ≤ 1 / 2
    have a1 : ((2 * p.getD 2 0 : ℤ) : ℝ) ≤ D := by exact_mod_cast hz1
    have a2 : ((-D : ℤ) : ℝ) ≤ ((2 * p.getD 2 0 : ℤ) : ℝ) := by exact_mod_cast hz2
    push_cast at a1 a2
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hD']; linarith
    · rw [div_le_iff₀ hD']; linarith
  · show (D : ℝ) * (((p.getD j.val 0 : ℤ) : ℝ) / D) = _
    field_simp

end

end PackLean.NS5L
