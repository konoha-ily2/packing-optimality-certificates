import PackLean.NS5L.AntiVert

/-!
# NS5L：駒 ＝ 頂点の凸包（2026-12-06、NS5Lf3、点検 NS5Lr の指摘 1 の残り）

`AntiVert.lean` の片側（頂点の凸包 ⊆ 駒）に、逆向き（駒 ⊆ 頂点の凸包）を足して等式にする。
`3 ≤ m` の一般の `m` で示す（角柱の m = 5・6・8・12、反角柱の m = 4・5 はその特別な場合）。

* `prism_eq_convexHull`：`prism m L = convexHull ℝ (prismV m L)`（`0 ≤ L`）。
* `antiprism_eq_convexHull`：`antiprism m = convexHull ℝ (apVert m '' Set.Iio (2 * m))`。

道筋（`plan/NS5Lr_review.md` 10 節）：水平の断面で考える。点 `y` が凸包に入らないとすると、分離定理
（`geometric_hahn_banach_closed_point`）で一次関数 `f` が分ける。`f` の水平の部分を隣り合う 2 本の
面の法線の非負の和に書く（`sector_comb`）と、`f(y)` は断面の角の点 `W_j` での値以下になり矛盾
（`slice_mem_convexHull`）。`W_j` は縦（反角柱では斜め）の辺の上の点なので、頂点の凸包に入る。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-! ## 1. 扇形の補題（平面） -/

/-- 角度の刻み `δ`（`0 < δ < π`、`N δ = 2π`）の単位ベクトル `u_j = (cos jδ, sin jδ)` について、平面の
どの向き `(f₀, f₁)` も、隣り合う `u_j`・`u_{j+1}`（`j < N`）の非負の和に書ける。 -/
theorem sector_comb {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π) (hN : (N : ℝ) * δ = 2 * π)
    (f0 f1 : ℝ) : ∃ j : ℕ, j < N ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      f0 = a * cos (j * δ) + b * cos ((j + 1 : ℕ) * δ) ∧
      f1 = a * sin (j * δ) + b * sin ((j + 1 : ℕ) * δ) := by
  set z : ℂ := ⟨f0, f1⟩
  set r := ‖z‖
  have hc : r * cos (Complex.arg z) = f0 := Complex.norm_mul_cos_arg z
  have hs : r * sin (Complex.arg z) = f1 := Complex.norm_mul_sin_arg z
  obtain ⟨ψ, hψ0, hψ1, hcψ, hsψ⟩ : ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ < 2 * π ∧
      cos ψ = cos (Complex.arg z) ∧ sin ψ = sin (Complex.arg z) := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    by_cases hneg : Complex.arg z < 0
    · exact ⟨Complex.arg z + 2 * π, by linarith, by linarith, cos_add_two_pi _, sin_add_two_pi _⟩
    · exact ⟨Complex.arg z, by linarith, by linarith [pi_pos], rfl, rfl⟩
  set j := ⌊ψ / δ⌋₊
  have hq0 : 0 ≤ ψ / δ := div_nonneg hψ0 hδ0.le
  have hj1 : (j : ℝ) ≤ ψ / δ := Nat.floor_le hq0
  have hj2 : ψ / δ < j + 1 := Nat.lt_floor_add_one _
  have hjN : j < N := by
    have : ψ / δ < N := by rw [div_lt_iff₀ hδ0, hN]; exact hψ1
    exact_mod_cast hj1.trans_lt this
  have hj1' : (j : ℝ) * δ ≤ ψ := (le_div_iff₀ hδ0).mp hj1
  have hj2' : ψ < (j + 1) * δ := (div_lt_iff₀ hδ0).mp hj2
  set ε := ψ - j * δ with hεdef
  have hε0 : 0 ≤ ε := by linarith
  have hε1 : ε < δ := by linarith
  have hsd : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0 hδπ
  have hψ : ψ = j * δ + ε := by ring
  have e1 : ((j + 1 : ℕ) : ℝ) * δ = j * δ + δ := by push_cast; ring
  have kc : ∀ φ, sin (δ - ε) * cos φ + sin ε * cos (φ + δ) = sin δ * cos (φ + ε) := fun φ => by
    rw [sin_sub, cos_add, cos_add]; ring
  have ks : ∀ φ, sin (δ - ε) * sin φ + sin ε * sin (φ + δ) = sin δ * sin (φ + ε) := fun φ => by
    rw [sin_sub, sin_add, sin_add]; ring
  refine ⟨j, hjN, r * sin (δ - ε) / sin δ, r * sin ε / sin δ, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ sin (δ - ε) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    positivity
  · have : 0 ≤ sin ε := sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
    positivity
  · rw [e1, ← hc, ← hcψ, hψ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      eq_div_iff hsd.ne']
    linear_combination (-r) * kc (j * δ)
  · rw [e1, ← hs, ← hsψ, hψ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      eq_div_iff hsd.ne']
    linear_combination (-r) * ks (j * δ)

/-! ## 2. 断面の補題 -/

/-- `E3` の上の一次関数は座標の一次式。 -/
theorem dual_E3 (f : StrongDual ℝ E3) (v : E3) :
    f v = v 0 * f (EuclideanSpace.single 0 1) + v 1 * f (EuclideanSpace.single 1 1)
      + v 2 * f (EuclideanSpace.single 2 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [Fin.sum_univ_three, map_add, map_smul]

/-- 断面の補題：`y` と、高さが `y₂` の点 `W_j`（`j < N`）があり、`y` は面 `j ≤ N` の内側
（`u_j·y ≤ s_j`）、`W_j` は面 `j`・`j+1` の上か外側（`u_j·W_j ≥ s_j`、`u_{j+1}·W_j ≥ s_{j+1}`）なら、
`y` は `W_j` たちの凸包に入る。 -/
theorem slice_mem_convexHull {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < π)
    (hN : (N : ℝ) * δ = 2 * π) (s : ℕ → ℝ) (W : ℕ → E3) (y : E3)
    (hWz : ∀ j < N, W j 2 = y 2)
    (hW1 : ∀ j < N, s j ≤ cos (j * δ) * W j 0 + sin (j * δ) * W j 1)
    (hW2 : ∀ j < N, s (j + 1) ≤ cos ((j + 1 : ℕ) * δ) * W j 0 + sin ((j + 1 : ℕ) * δ) * W j 1)
    (hy : ∀ j ≤ N, cos (j * δ) * y 0 + sin (j * δ) * y 1 ≤ s j) :
    y ∈ convexHull ℝ (W '' Set.Iio N) := by
  by_contra hny
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (((Set.finite_Iio N).image W).isClosed_convexHull ℝ) hny
  obtain ⟨j, hj, a, b, ha, hb, h0, h1⟩ :=
    sector_comb hδ0 hδπ hN (f (EuclideanSpace.single 0 1)) (f (EuclideanSpace.single 1 1))
  have hWj := hf (W j) (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
  rw [dual_E3] at hWj hu
  rw [h0, h1, hWz j hj] at hWj
  rw [h0, h1] at hu
  have y1 := mul_le_mul_of_nonneg_left (hy j hj.le) ha
  have y2 := mul_le_mul_of_nonneg_left (hy (j + 1) hj) hb
  have w1 := mul_le_mul_of_nonneg_left (hW1 j hj) ha
  have w2 := mul_le_mul_of_nonneg_left (hW2 j hj) hb
  nlinarith

/-! ## 3. 角柱 -/

/-- 角柱の頂点（角度 `(2j+1)π/m`・半径 `circR m`・高さ `±L/2`）の集合。 -/
def prismV (m : ℕ) (L : ℝ) : Set E3 :=
  {y | ∃ j : ℕ, y 0 = circR m * cos ((2 * j + 1) * (π / m)) ∧
    y 1 = circR m * sin ((2 * j + 1) * (π / m)) ∧ |y 2| = L / 2}

/-- 角度 `A` の単位ベクトルと、角度 `B`・半径 `R` の点の内積。 -/
theorem dot_ang (A B R : ℝ) : cos A * (R * cos B) + sin A * (R * sin B) = R * cos (A - B) := by
  rw [cos_sub]; ring

/-- 駒 ⊆ 頂点の凸包（角柱）。 -/
theorem prism_subset_convexHull {m : ℕ} (hm : 3 ≤ m) (L : ℝ) :
    prism m L ⊆ convexHull ℝ (prismV m L) := by
  intro y hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hRc := circR_mul_cos hm
  have hL : 0 ≤ L / 2 := (abs_nonneg (y 2)).trans hy.2
  set a := π / m with ha
  set W : ℕ → E3 := fun k =>
    !₂[circR m * cos ((2 * k + 1) * a), circR m * sin ((2 * k + 1) * a), y 2] with hW
  have hsub : W '' Set.Iio m ⊆ convexHull ℝ (prismV m L) := by
    rintro _ ⟨k, -, rfl⟩
    set T : E3 := !₂[circR m * cos ((2 * k + 1) * a), circR m * sin ((2 * k + 1) * a), L / 2]
    set B : E3 := !₂[circR m * cos ((2 * k + 1) * a), circR m * sin ((2 * k + 1) * a), -(L / 2)]
    have hT : T ∈ prismV m L := ⟨k, rfl, rfl, by simp [T, abs_of_nonneg hL]⟩
    have hB : B ∈ prismV m L := ⟨k, rfl, rfl, by simp [B, abs_of_nonneg hL]⟩
    apply segment_subset_convexHull hT hB
    have hz := abs_le.mp hy.2
    rcases eq_or_lt_of_le hL with h0 | hpos
    · refine ⟨1, 0, by norm_num, le_refl _, by norm_num, ?_⟩
      have : y 2 = L / 2 := by linarith [hz.1, hz.2]
      ext i; fin_cases i <;> simp [T, B, W, this]
    · have hL0 : L ≠ 0 := by intro h; rw [h] at hpos; linarith
      refine ⟨(L / 2 + y 2) / L, (L / 2 - y 2) / L, div_nonneg (by linarith) (by linarith),
        div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
      ext i; fin_cases i <;> simp [T, B, W] <;> field_simp <;> ring
  refine convexHull_min hsub (convex_convexHull ℝ _) ?_
  have hδ : 2 * a < π := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have : a ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) this
    linarith [pi_pos]
  refine slice_mem_convexHull (N := m) (δ := 2 * a) (by positivity) hδ
    (by rw [ha]; field_simp) (fun _ => inr m) W y (fun j _ => by simp [W]) ?_ ?_ ?_
  · intro j _
    have e : (2 * (j : ℝ) + 1) * a = j * (2 * a) + a := by ring
    simp [W]
    rw [dot_ang, e, show (j : ℝ) * (2 * a) - (j * (2 * a) + a) = -a by ring, cos_neg, hRc]
  · intro j _
    simp [W]
    rw [dot_ang, show ((j : ℝ) + 1) * (2 * a) - (2 * (j : ℝ) + 1) * a = a by ring, hRc]
  · intro j hj
    rcases eq_or_lt_of_le hj with he | hlt
    · have h0 := hy.1 ⟨0, by omega⟩
      have e : (m : ℝ) * (2 * a) = 0 + 2 * π := by rw [ha]; field_simp; ring
      norm_num at h0
      rw [he, e, cos_add_two_pi, sin_add_two_pi, cos_zero, sin_zero]
      linarith
    · have h0 := hy.1 ⟨j, hlt⟩
      have e : 2 * π * ((j : ℕ) : ℝ) / m = j * (2 * a) := by rw [ha]; ring
      simpa only [e] using h0

/-- **駒 ＝ 頂点の凸包（角柱）。** -/
theorem prism_eq_convexHull {m : ℕ} (hm : 3 ≤ m) {L : ℝ} :
    prism m L = convexHull ℝ (prismV m L) :=
  subset_antisymm (prism_subset_convexHull hm L) (convexHull_prismVert_subset hm L)

/-! ## 4. 反角柱 -/

theorem apVert_add_period {m : ℕ} (hm : 0 < m) (n q : ℕ) :
    apVert m (n + 2 * m * q) = apVert m n := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hang : ((n + 2 * m * q : ℕ) : ℝ) * (π / m) = n * (π / m) + q * (2 * π) := by
    push_cast; field_simp
  have hsg : ((-1 : ℝ)) ^ (n + 2 * m * q) = (-1) ^ n := by
    rw [pow_add, pow_mul]; simp
  unfold apVert
  rw [hang, hsg, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

theorem apVert_mem_image {m : ℕ} (hm : 0 < m) (n : ℕ) : apVert m n ∈ apVert m '' Set.Iio (2 * m) :=
  ⟨n % (2 * m), Nat.mod_lt _ (by omega), by
    conv_rhs => rw [← Nat.mod_add_div n (2 * m)]
    rw [apVert_add_period hm]⟩

/-- 駒 ⊆ 頂点の凸包（反角柱）。 -/
theorem antiprism_subset_convexHull {m : ℕ} (hm : 3 ≤ m) :
    antiprism m ⊆ convexHull ℝ (apVert m '' Set.Iio (2 * m)) := by
  intro y hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hh := antiH_pos hm
  have hRc := circR_mul_cos hm
  rw [mem_antiprism_iff (by omega)] at hy
  obtain ⟨hz, hF⟩ := hy
  set a := π / m with ha
  set z := y 2 with hzdef
  set lam : ℕ → ℝ := fun j => (1 + (-1) ^ j * (2 * z / antiH m)) / 2 with hlam
  set W : ℕ → E3 := fun j => lam j • apVert m j + (1 - lam j) • apVert m (j + 1) with hW
  have ht := abs_le.mp hz
  have ht1 : 2 * z / antiH m ≤ 1 := (div_le_one hh).mpr (by linarith)
  have ht0 : -1 ≤ 2 * z / antiH m := (le_div_iff₀ hh).mpr (by linarith)
  have hsub : W '' Set.Iio (2 * m) ⊆ convexHull ℝ (apVert m '' Set.Iio (2 * m)) := by
    rintro _ ⟨j, -, rfl⟩
    apply segment_subset_convexHull (apVert_mem_image (by omega) j)
      (apVert_mem_image (by omega) (j + 1))
    refine ⟨lam j, 1 - lam j, ?_, ?_, by ring, rfl⟩ <;>
      rcases neg_one_pow_eq_or ℝ j with e | e <;> simp only [hlam, e] <;> linarith
  refine convexHull_min hsub (convex_convexHull ℝ _) ?_
  have hδ : a < π := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have : a ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) this
    linarith [pi_pos]
  have hev : ∀ j : ℕ, W j 0 = lam j * (circR m * cos (j * a))
      + (1 - lam j) * (circR m * cos ((j + 1 : ℕ) * a)) := fun j => by simp [W, apVert_0, ha]
  have hev1 : ∀ j : ℕ, W j 1 = lam j * (circR m * sin (j * a))
      + (1 - lam j) * (circR m * sin ((j + 1 : ℕ) * a)) := fun j => by simp [W, apVert_1, ha]
  refine slice_mem_convexHull (N := 2 * m) (δ := a) (by positivity) hδ
    (by rw [ha]; push_cast; field_simp)
    (fun j => (circR m + inr m) / 2 + (-1) ^ j * (circR m - inr m) * z / antiH m) W y
    ?_ ?_ ?_ ?_
  · intro j _
    simp only [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apVert_2, hlam]
    rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [pow_succ, e] <;> field_simp <;> ring
  · intro j _
    have p1 : cos (j * a) * W j 0 + sin (j * a) * W j 1
        = lam j * (circR m * cos (j * a - j * a))
          + (1 - lam j) * (circR m * cos (j * a - ((j + 1 : ℕ) : ℝ) * a)) := by
      rw [hev, hev1, ← dot_ang, ← dot_ang]; ring
    rw [p1, sub_self, cos_zero, show (j : ℝ) * a - ((j + 1 : ℕ) : ℝ) * a = -a by push_cast; ring,
      cos_neg, hRc, hlam]
    apply le_of_eq
    field_simp
    ring
  · intro j _
    have p1 : cos ((j + 1 : ℕ) * a) * W j 0 + sin ((j + 1 : ℕ) * a) * W j 1
        = lam j * (circR m * cos (((j + 1 : ℕ) : ℝ) * a - j * a))
          + (1 - lam j) * (circR m * cos (((j + 1 : ℕ) : ℝ) * a - ((j + 1 : ℕ) : ℝ) * a)) := by
      rw [hev, hev1, ← dot_ang, ← dot_ang]; ring
    rw [p1, sub_self, cos_zero, show ((j + 1 : ℕ) : ℝ) * a - j * a = a by push_cast; ring,
      hRc, hlam, pow_succ]
    apply le_of_eq
    field_simp
    ring
  · intro j _
    have h0 := hF j
    unfold apF apB at h0
    have e : π * (j : ℝ) / m = j * a := by rw [ha]; ring
    rw [e, pow_succ] at h0
    rw [← mul_le_mul_iff_of_pos_left hh]
    have : antiH m * ((circR m + inr m) / 2 + (-1) ^ j * (circR m - inr m) * z / antiH m)
        = antiH m * (circR m + inr m) / 2 + (-1) ^ j * (circR m - inr m) * z := by
      field_simp
    rw [this]
    linarith

/-- **駒 ＝ 頂点の凸包（反角柱）。** -/
theorem antiprism_eq_convexHull {m : ℕ} (hm : 3 ≤ m) :
    antiprism m = convexHull ℝ (apVert m '' Set.Iio (2 * m)) :=
  subset_antisymm (antiprism_subset_convexHull hm) (convexHull_apVert_subset hm)

end

end PackLean.NS5L
