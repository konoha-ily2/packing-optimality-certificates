import PackLean.NS5L.Pent

/-!
# NS5L 段 5：正五角形の正確な数（`√5` と `tan 18°` で書く、2026-12-07）

設計 `plan/NS5L_design.md` 37 節。pr5l2・pr5l15（五角柱の断面の型）の近傍・像・上界で使う。

正五角形（辺 1）の数は体 `ℚ(√5, w)`、`w = tan 18° = √(1 − 2√5/5)` に入る（基底 `1, √5, w, √5 w`）：

* `sin 36° = (5w + P)/4`、`sin 72° = (5w + 3P)/4`（`P = √5 w`）、`cos 36° = (1 + √5)/4`、`cos 72° = (√5 − 1)/4`。
* `inr 5 = (2w + P)/2`、`circR 5 = (3w + P)/2`。
* 頂点（角 `(2k+1)π/5`）の `2·(x, y)`：`(K, 1)`・`(−A1, φ)`・`(−A2, 0)`・`(−A1, −φ)`・`(K, −1)`、
  `K = 2w + P`、`A1 = (w + P)/2`、`A2 = 3w + P`、`φ = (1 + √5)/2`。
* `s* = (55w + 25P)/4 − (15 + 5√5)/4 = (√(650 + 290√5) − 15 − 5√5)/4`（`S5_closed`）。

等式はどれも `√5² = 5`・`5w² = 5 − 2√5` の `linear_combination`（係数は sympy の割り算）。
-/

namespace PackLean.NS5L.P5

open Real PackLean.Formal PackLean.NS5L

noncomputable section

/-- `w = tan 18°`。 -/
def Wc : ℝ := √(1 - 2 * √5 / 5)

/-- `P = √5 w`。 -/
def Pc : ℝ := √5 * Wc

def Kc : ℝ := 2 * Wc + Pc
def A1c : ℝ := (Wc + Pc) / 2
def A2c : ℝ := 3 * Wc + Pc
def Phc : ℝ := (1 + √5) / 2

/-- `s*`（pr5l2・pr5l15）。 -/
def S5 : ℝ := (55 * Wc + 25 * Pc) / 4 - (15 + 5 * √5) / 4

theorem sqrt_between {x a b : ℝ} (hb : 0 ≤ b) (ha : a ^ 2 ≤ x) (hb2 : x ≤ b ^ 2) : a ≤ √x ∧ √x ≤ b :=
  ⟨Real.le_sqrt_of_sq_le ha, (Real.sqrt_le_sqrt hb2).trans_eq (Real.sqrt_sq hb)⟩

theorem h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_40 : (22360679774997896964091736687312762354406 : ℝ) / 10 ^ 40 ≤ √5 ∧
    √5 ≤ 22360679774997896964091736687312762354407 / 10 ^ 40 :=
  sqrt_between (by norm_num) (by norm_num) (by norm_num)

theorem arg_nonneg : (0 : ℝ) ≤ 1 - 2 * √5 / 5 := by
  have := sqrt5_40.2
  have e : (22360679774997896964091736687312762354407 : ℝ) / 10 ^ 40 ≤ 5 / 2 := by norm_num
  linarith

theorem hW : 5 * Wc ^ 2 = 5 - 2 * √5 := by
  have : Wc ^ 2 = 1 - 2 * √5 / 5 := Real.sq_sqrt arg_nonneg
  linarith

theorem Wc_40 : (32491969623290632615587141221513446495 : ℝ) / 10 ^ 38 ≤ Wc ∧
    Wc ≤ 32491969623290632615587141221513446496 / 10 ^ 38 := by
  obtain ⟨l, u⟩ := sqrt5_40
  have e1 : ((32491969623290632615587141221513446495 : ℝ) / 10 ^ 38) ^ 2
      ≤ 1 - 2 * (22360679774997896964091736687312762354407 / 10 ^ 40) / 5 := by norm_num
  have e2 : 1 - 2 * ((22360679774997896964091736687312762354406 : ℝ) / 10 ^ 40) / 5
      ≤ (32491969623290632615587141221513446496 / 10 ^ 38) ^ 2 := by norm_num
  exact sqrt_between (by norm_num) (by linarith) (by linarith)

theorem Pc_eq : Pc = √(5 - 2 * √5) := by
  unfold Pc Wc
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
  congr 1
  ring

theorem Pc_40 : (72654252800536088589546675748061874961 : ℝ) / 10 ^ 38 ≤ Pc ∧
    Pc ≤ 72654252800536088589546675748061874962 / 10 ^ 38 := by
  obtain ⟨l, u⟩ := sqrt5_40
  have e1 : ((72654252800536088589546675748061874961 : ℝ) / 10 ^ 38) ^ 2
      ≤ 5 - 2 * (22360679774997896964091736687312762354407 / 10 ^ 40) := by norm_num
  have e2 : 5 - 2 * ((22360679774997896964091736687312762354406 : ℝ) / 10 ^ 40)
      ≤ (72654252800536088589546675748061874962 / 10 ^ 38) ^ 2 := by norm_num
  rw [Pc_eq]
  exact sqrt_between (by norm_num) (by linarith) (by linarith)

/-- 粗い囲み（符号の議論用）。 -/
theorem bnd : (2236 : ℝ) / 1000 ≤ √5 ∧ √5 ≤ 2237 / 1000 ∧ (3249 : ℝ) / 10000 ≤ Wc ∧ Wc ≤ 3250 / 10000 ∧
    (7265 : ℝ) / 10000 ≤ Pc ∧ Pc ≤ 7266 / 10000 := by
  obtain ⟨a1, a2⟩ := sqrt5_40
  obtain ⟨b1, b2⟩ := Wc_40
  obtain ⟨c1, c2⟩ := Pc_40
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) a1
  · exact le_trans a2 (by norm_num)
  · exact le_trans (by norm_num) b1
  · exact le_trans b2 (by norm_num)
  · exact le_trans (by norm_num) c1
  · exact le_trans c2 (by norm_num)

theorem Wc_pos : 0 < Wc := by
  have := bnd.2.2.1
  linarith

theorem Pc_pos : 0 < Pc := by
  have := bnd.2.2.2.2.1
  linarith

/-! ## 三角関数の値 -/

theorem sin_pi5 : sin (π / 5) = (5 * Wc + Pc) / 4 := by
  have hs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsq := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at hsq
  have hx : 0 < (5 * Wc + Pc) / 4 := by
    have := Wc_pos
    have := Pc_pos
    linarith
  have h5 := h5
  have hW := hW
  have key : (sin (π / 5) - (5 * Wc + Pc) / 4) * (sin (π / 5) + (5 * Wc + Pc) / 4) = 0 := by
    simp only [Pc]
    linear_combination hsq + (-√5 ^ 2 / 80 - √5 / 8 - 5 / 16) * hW + (√5 / 40 + 1 / 8) * h5
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · linarith

theorem sin_2pi5 : sin (2 * π / 5) = (5 * Wc + 3 * Pc) / 4 := by
  have h5 := h5
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, sin_two_mul, sin_pi5, cos_pi_div_five]
  simp only [Pc]
  linear_combination (Wc / 8) * h5

theorem sin_4pi5 : sin (4 * π / 5) = (5 * Wc + Pc) / 4 := by
  rw [show 4 * π / 5 = π - π / 5 by ring, sin_pi_sub, sin_pi5]

theorem cast5 : ((5 : ℕ) : ℝ) = 5 := by norm_num

theorem circR5_eq : circR 5 = (3 * Wc + Pc) / 2 := by
  have h5 := h5
  have hW := hW
  have h : (2 * ((5 * Wc + Pc) / 4)) * ((3 * Wc + Pc) / 2) = 1 := by
    simp only [Pc]
    linear_combination (√5 ^ 2 / 20 + 2 * √5 / 5 + 3 / 4) * hW + (-√5 / 10 - 11 / 20) * h5
  rw [circR, cast5, sin_pi5, one_div]
  exact inv_eq_of_mul_eq_one_right h

theorem inr5_eq : inr 5 = Kc / 2 := by
  have h5 := h5
  rw [← circR_mul_cos (by norm_num : 3 ≤ 5), circR5_eq, cast5, cos_pi_div_five]
  simp only [Kc, Pc]
  linear_combination (Wc / 8) * h5

/-! ## 側面の 5 枚（正確な形） -/

theorem face5 {L : ℝ} {p : E3} (hp : p ∈ prism 5 L) (n : ℕ) (hn : n < 5) :
    cos (2 * π * ((n : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) * p 0 + sin (2 * π * ((n : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) * p 1
      ≤ inr 5 :=
  hp.1 ⟨n, hn⟩

/-- 五角柱の側面 5 枚（法線の角 `0°`・`72°`・`144°`・`216°`・`288°`）と上下の面。 -/
theorem prism5_faces {L : ℝ} {p : E3} (hp : p ∈ prism 5 L) :
    p 0 ≤ Kc / 2 ∧
      (√5 - 1) / 4 * p 0 + (5 * Wc + 3 * Pc) / 4 * p 1 ≤ Kc / 2 ∧
      -(1 + √5) / 4 * p 0 + (5 * Wc + Pc) / 4 * p 1 ≤ Kc / 2 ∧
      -(1 + √5) / 4 * p 0 - (5 * Wc + Pc) / 4 * p 1 ≤ Kc / 2 ∧
      (√5 - 1) / 4 * p 0 - (5 * Wc + 3 * Pc) / 4 * p 1 ≤ Kc / 2 ∧ |p 2| ≤ L / 2 := by
  have k0 := face5 hp 0 (by norm_num)
  have k1 := face5 hp 1 (by norm_num)
  have k2 := face5 hp 2 (by norm_num)
  have k3 := face5 hp 3 (by norm_num)
  have k4 := face5 hp 4 (by norm_num)
  rw [show 2 * π * ((0 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 0 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_zero, sin_zero, inr5_eq] at k0
  rw [show 2 * π * ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 * π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_2pi5, sin_2pi5,
    inr5_eq] at k1
  rw [show 2 * π * ((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 4 * π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_4pi5, sin_4pi5,
    inr5_eq] at k2
  rw [show 2 * π * ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 * π - 4 * π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_two_pi_sub,
    sin_two_pi_sub, cos_4pi5, sin_4pi5, inr5_eq] at k3
  rw [show 2 * π * ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 * π - 2 * π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_two_pi_sub,
    sin_two_pi_sub, cos_2pi5, sin_2pi5, inr5_eq] at k4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, hp.2⟩

/-! ## 頂点 -/

/-- `2·(頂点 k)` の `x`（`k` は角 `(2k+1)π/5`、`k ≥ 4` は `k = 4` の頂点）。 -/
def vX : ℕ → ℝ
  | 0 => Kc
  | 1 => -A1c
  | 2 => -A2c
  | 3 => -A1c
  | _ => Kc

/-- `2·(頂点 k)` の `y`。 -/
def vY : ℕ → ℝ
  | 0 => 1
  | 1 => Phc
  | 2 => 0
  | 3 => -Phc
  | _ => -1

theorem circ_c : circR 5 * ((1 + √5) / 4) = Kc / 2 := by
  have h5 := h5
  rw [circR5_eq]
  simp only [Kc, Pc]
  linear_combination (Wc / 8) * h5

theorem circ_s : circR 5 * ((5 * Wc + Pc) / 4) = 1 / 2 := by
  have h5 := h5
  have hW := hW
  rw [circR5_eq]
  simp only [Pc]
  linear_combination (√5 ^ 2 / 40 + √5 / 5 + 3 / 8) * hW + (-√5 / 20 - 11 / 40) * h5

theorem circ_c2 : circR 5 * ((√5 - 1) / 4) = A1c / 2 := by
  have h5 := h5
  rw [circR5_eq]
  simp only [A1c, Pc]
  linear_combination (Wc / 8) * h5

theorem circ_s2 : circR 5 * ((5 * Wc + 3 * Pc) / 4) = Phc / 2 := by
  have h5 := h5
  have hW := hW
  rw [circR5_eq]
  simp only [Phc, Pc]
  linear_combination (3 * √5 ^ 2 / 40 + 7 * √5 / 20 + 3 / 8) * hW + (-3 * √5 / 20 - 13 / 40) * h5

/-- 表の値は正五角形の頂点（角 `(2j+1)π/5`、半径 `circR 5`）。 -/
theorem vtab (j : ℕ) (hj : j < 5) :
    circR 5 * cos ((2 * ((j : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ))) = vX j / 2 ∧
      circR 5 * sin ((2 * ((j : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ))) = vY j / 2 := by
  have c0 := circ_c
  have s0 := circ_s
  have c2 := circ_c2
  have s2 := circ_s2
  interval_cases j
  · rw [show (2 * ((0 : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ)) = π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_pi_div_five,
      sin_pi5]
    exact ⟨c0, s0⟩
  · rw [show (2 * ((1 : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ)) = π - 2 * π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_pi_sub,
      sin_pi_sub, cos_2pi5, sin_2pi5]
    refine ⟨?_, s2⟩
    show circR 5 * -((√5 - 1) / 4) = -A1c / 2
    linear_combination (-1 : ℝ) * c2
  · rw [show (2 * ((2 : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ)) = π by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_pi, sin_pi,
      circR5_eq]
    refine ⟨?_, ?_⟩
    · show (3 * Wc + Pc) / 2 * -1 = -A2c / 2
      unfold A2c; ring
    · show (3 * Wc + Pc) / 2 * 0 = (0 : ℝ) / 2
      ring
  · rw [show (2 * ((3 : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ)) = 2 * π / 5 + π by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring, cos_add_pi,
      sin_add_pi, cos_2pi5, sin_2pi5]
    refine ⟨?_, ?_⟩
    · show circR 5 * -((√5 - 1) / 4) = -A1c / 2
      linear_combination (-1 : ℝ) * c2
    · show circR 5 * -((5 * Wc + 3 * Pc) / 4) = -Phc / 2
      linear_combination (-1 : ℝ) * s2
  · rw [show (2 * ((4 : ℕ) : ℝ) + 1) * (π / ((5 : ℕ) : ℝ)) = 2 * π - π / 5 by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; ring,
      cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_five, sin_pi5]
    refine ⟨c0, ?_⟩
    show circR 5 * -((5 * Wc + Pc) / 4) = (-1 : ℝ) / 2
    linear_combination (-1 : ℝ) * s0

theorem vmem {L : ℝ} (j : ℕ) (hj : j < 5) (y : E3) (h0 : y 0 = vX j / 2) (h1 : y 1 = vY j / 2)
    (h2 : |y 2| = L / 2) : y ∈ prism 5 L :=
  prism_vertex_mem (by norm_num) j y (by rw [h0, (vtab j hj).1]) (by rw [h1, (vtab j hj).2]) h2

/-- 表の頂点（`y` の符号を変えたものも）は五角柱の中。 -/
theorem vert5_mem {L : ℝ} (n : ℕ) {a : ℝ} (ha : a = 1 ∨ a = -1) (y : E3) (h0 : y 0 = vX n / 2)
    (h1 : y 1 = a * (vY n / 2)) (h2 : |y 2| = L / 2) : y ∈ prism 5 L := by
  rcases ha with rfl | rfl
  · rw [one_mul] at h1
    rcases n with _ | _ | _ | _ | n
    · exact vmem 0 (by norm_num) y h0 h1 h2
    · exact vmem 1 (by norm_num) y h0 h1 h2
    · exact vmem 2 (by norm_num) y h0 h1 h2
    · exact vmem 3 (by norm_num) y h0 h1 h2
    · exact vmem 4 (by norm_num) y h0 h1 h2
  · rcases n with _ | _ | _ | _ | n
    · refine vmem 4 (by norm_num) y h0 ?_ h2
      rw [h1]; show -1 * ((1 : ℝ) / 2) = (-1 : ℝ) / 2; ring
    · refine vmem 3 (by norm_num) y h0 ?_ h2
      rw [h1]; show -1 * (Phc / 2) = -Phc / 2; ring
    · refine vmem 2 (by norm_num) y h0 ?_ h2
      rw [h1]; show -1 * ((0 : ℝ) / 2) = (0 : ℝ) / 2; ring
    · refine vmem 1 (by norm_num) y h0 ?_ h2
      rw [h1]; show -1 * (-Phc / 2) = Phc / 2; ring
    · refine vmem 0 (by norm_num) y h0 ?_ h2
      rw [h1]; show -1 * ((-1 : ℝ) / 2) = (1 : ℝ) / 2; ring

/-! ## `s*` の閉じた式 -/

/-- `s* = (√(650 + 290√5) − 15 − 5√5)/4`（`pp/newsolids/opt2/README.md` 5.3 節の形）。 -/
theorem S5_closed : S5 = (√(650 + 290 * √5) - 15 - 5 * √5) / 4 := by
  have h5 := h5
  have hW := hW
  have hp : 0 ≤ 55 * Wc + 25 * Pc := by
    have := Wc_pos
    have := Pc_pos
    linarith
  have e : √(650 + 290 * √5) = 55 * Wc + 25 * Pc := by
    rw [← Real.sqrt_sq hp]
    congr 1
    simp only [Pc]
    linear_combination (-125*√5^2 - 550*√5 - 605) * hW + (250*√5 + 475) * h5
  rw [e]
  unfold S5
  ring

end

end PackLean.NS5L.P5
