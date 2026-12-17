import PackLean.NS5L.Anti

/-!
# NS5L：反角柱の頂点（2026-12-05、点検 NS5Lr の指摘 1 の前半）

`antiprism m`（半空間の形）について、角柱の `prism_vertex_mem`・`circR_chord` と同じ扱いの確かめ。
頂点 `n`（`n = 0, …, 2m−1`）は角度 `nπ/m`・半径 `R = circR m`・高さ `(−1)ⁿ h/2`（`h = antiH m`）。
`n` が偶数なら上の `m` 角形、奇数なら下の `m` 角形（`Spec.lean` の頭書きの頂点と同じ）。

* `apVert_mem`：頂点 `2m` 個はどれも駒に入る。
* `apVert_dist_succ`：頂点 `n` と `n+1`（上と下を結ぶ三角形の辺）の距離は 1。
* `apVert_dist_two`：頂点 `n` と `n+2`（同じ面の正 `m` 角形の辺）の距離は 1。

* `convexHull_apVert_subset`・`convexHull_prismVert_subset`：頂点の凸包は駒に入る（片側）。

逆向き（駒が頂点の凸包に入る）はここには無いので、駒が頂点の凸包と等しいことはまだ Lean に無い。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-- 反角柱の頂点 `n`：角度 `nπ/m`、半径 `circR m`、高さ `(−1)ⁿ · antiH m / 2`。 -/
def apVert (m n : ℕ) : E3 :=
  !₂[circR m * cos (n * (π / m)), circR m * sin (n * (π / m)), (-1) ^ n * antiH m / 2]

theorem apVert_0 (m n : ℕ) : apVert m n 0 = circR m * cos (n * (π / m)) := rfl
theorem apVert_1 (m n : ℕ) : apVert m n 1 = circR m * sin (n * (π / m)) := rfl
theorem apVert_2 (m n : ℕ) : apVert m n 2 = (-1) ^ n * antiH m / 2 := rfl

/-- 三角形の面 `j` の左辺から右辺を引いたものを、頂点 `n` で書くと
`h·(R cos((j−n)π/m) − (R+ρ)/2) + (−1)^(j+1+n)·(R−ρ)·h/2`。 -/
theorem apVert_face (m n j : ℕ) :
    antiH m * (cos (π * j / m) * apVert m n 0 + sin (π * j / m) * apVert m n 1)
      + (-1) ^ (j + 1) * (circR m - inr m) * apVert m n 2
    = antiH m * (circR m * cos (((j : ℤ) - n : ℤ) * (π / m)))
      + (-1) ^ (j + 1 + n) * (circR m - inr m) * (antiH m / 2) := by
  rw [apVert_0, apVert_1, apVert_2]
  push_cast
  rw [sub_mul, cos_sub, pow_add]
  have e : π * (j : ℝ) / m = j * (π / m) := by ring
  rw [e]
  ring

/-- 頂点 `2m` 個（`n` は何でもよい）は駒に入る。 -/
theorem apVert_mem {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : apVert m n ∈ antiprism m := by
  have hh := antiH_pos hm
  have hR := circR_nonneg hm
  have hRc := circR_mul_cos hm
  refine ⟨?_, fun j => ?_⟩
  · rw [apVert_2]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;> linarith
  · rw [apVert_face]
    have ev : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k => by rw [pow_mul]; norm_num
    -- 偶数の差：`R cos ≤ R`、奇数の差 `2q+1`：`R cos((2q+1)π/m) ≤ R cos(π/m) = ρ`
    have hE : ∀ x : ℝ, antiH m * (circR m * cos x) + (-1) * (circR m - inr m) * (antiH m / 2)
        ≤ antiH m * (circR m + inr m) / 2 := fun x => by
      have hc : circR m * cos x ≤ circR m := by nlinarith [cos_le_one x]
      nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
    have hO : ∀ q : ℤ, antiH m * (circR m * cos ((2 * q + 1) * (π / m)))
        + 1 * (circR m - inr m) * (antiH m / 2) ≤ antiH m * (circR m + inr m) / 2 := fun q => by
      have hc : circR m * cos ((2 * q + 1) * (π / m)) ≤ inr m := by
        rw [← hRc]; exact mul_le_mul_of_nonneg_left (cos_odd_le hm q) hR
      nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
    rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' (j : ℕ) with ⟨b, hb | hb⟩ <;> rw [hb]
    · rw [show 2 * b + 1 + 2 * a = 2 * (a + b) + 1 by ring, pow_succ, ev]
      simpa using hE _
    · rw [show 2 * b + 1 + 1 + 2 * a = 2 * (a + b + 1) by ring, ev]
      have := hO ((b : ℤ) - a)
      convert this using 4; push_cast; ring
    · rw [show 2 * b + 1 + (2 * a + 1) = 2 * (a + b + 1) by ring, ev]
      have := hO ((b : ℤ) - a - 1)
      convert this using 4; push_cast; ring
    · rw [show 2 * b + 1 + 1 + (2 * a + 1) = 2 * (a + b + 1) + 1 by ring, pow_succ, ev]
      simpa using hE _

theorem apVert_dist_sq (m n k : ℕ) :
    dist (apVert m n) (apVert m k) ^ 2
      = (circR m * cos (n * (π / m)) - circR m * cos (k * (π / m))) ^ 2
        + (circR m * sin (n * (π / m)) - circR m * sin (k * (π / m))) ^ 2
        + ((-1) ^ n * antiH m / 2 - (-1) ^ k * antiH m / 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs,
    apVert_0, apVert_0, apVert_1, apVert_1, apVert_2, apVert_2]

/-- 頂点 `n` と `n+1`（上と下を結ぶ辺）の距離は 1。 -/
theorem apVert_dist_succ {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : dist (apVert m n) (apVert m (n + 1)) = 1 := by
  have h := apVert_dist_sq m n (n + 1)
  have hH := antiH_sq hm
  have hs := sin_sq_add_cos_sq (n * (π / m))
  have hs' := sin_sq_add_cos_sq ((n + 1 : ℕ) * (π / m))
  have hcs : cos ((n + 1 : ℕ) * (π / m) - n * (π / m)) = cos (π / m) := by
    congr 1; push_cast; ring
  rw [cos_sub] at hcs
  have hp : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_succ (-1 : ℝ) n] at h
  have h1 : dist (apVert m n) (apVert m (n + 1)) ^ 2 = 1 := by
    rw [h]; linear_combination
      circR m ^ 2 * hs + circR m ^ 2 * hs' - 2 * circR m ^ 2 * hcs + antiH m ^ 2 * hp + hH
  have h0 := dist_nonneg (x := apVert m n) (y := apVert m (n + 1))
  nlinarith [h1]

/-- 頂点 `n` と `n+2`（同じ面の正 `m` 角形の辺）の距離は 1。 -/
theorem apVert_dist_two {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : dist (apVert m n) (apVert m (n + 2)) = 1 := by
  have h := apVert_dist_sq m n (n + 2)
  have hC := circR_chord hm
  have hs := sin_sq_add_cos_sq (n * (π / m))
  have hs' := sin_sq_add_cos_sq ((n + 2 : ℕ) * (π / m))
  have hcs : cos ((n + 2 : ℕ) * (π / m) - n * (π / m)) = cos (2 * (π / m)) := by
    congr 1; push_cast; ring
  rw [cos_sub] at hcs
  rw [pow_add (-1 : ℝ) n 2] at h
  have h1 : dist (apVert m n) (apVert m (n + 2)) ^ 2 = 1 := by
    rw [h]; linear_combination
      circR m ^ 2 * hs + circR m ^ 2 * hs' - 2 * circR m ^ 2 * hcs + hC
  have h0 := dist_nonneg (x := apVert m n) (y := apVert m (n + 2))
  nlinarith [h1]

/-! ## 凸性と、頂点の凸包が駒に入ること（片側だけ） -/

/-- 反角柱（半空間の交わり）は凸。 -/
theorem convex_antiprism (m : ℕ) : Convex ℝ (antiprism m) := by
  intro x hx y hy a b ha hb hab
  have e : ∀ i, (a • x + b • y) i = a * x i + b * y i := fun i => by simp
  refine ⟨?_, fun j => ?_⟩
  · rw [e]
    calc |a * x 2 + b * y 2| ≤ a * |x 2| + b * |y 2| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (antiH m / 2) + b * (antiH m / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = antiH m / 2 := by rw [← add_mul, hab, one_mul]
  · rw [e, e, e]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 j) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 j) hb
    calc _ = a * (antiH m * (cos (π * (j : ℕ) / m) * x 0 + sin (π * (j : ℕ) / m) * x 1)
              + (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * x 2)
            + b * (antiH m * (cos (π * (j : ℕ) / m) * y 0 + sin (π * (j : ℕ) / m) * y 1)
              + (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * y 2) := by ring
      _ ≤ a * (antiH m * (circR m + inr m) / 2) + b * (antiH m * (circR m + inr m) / 2) :=
          add_le_add h1 h2
      _ = antiH m * (circR m + inr m) / 2 := by rw [← add_mul, hab, one_mul]

/-- 頂点 `2m` 個の凸包は反角柱に入る（逆向き `antiprism m ⊆ convexHull` は Lean に無い）。 -/
theorem convexHull_apVert_subset {m : ℕ} (hm : 3 ≤ m) :
    convexHull ℝ (apVert m '' Set.Iio (2 * m)) ⊆ antiprism m :=
  convexHull_min (by rintro _ ⟨n, _, rfl⟩; exact apVert_mem hm n) (convex_antiprism m)

/-- 角柱（半空間の交わり）は凸。 -/
theorem convex_prism (m : ℕ) (L : ℝ) : Convex ℝ (prism m L) := by
  intro x hx y hy a b ha hb hab
  have e : ∀ i, (a • x + b • y) i = a * x i + b * y i := fun i => by simp
  refine ⟨fun k => ?_, ?_⟩
  · rw [e, e]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 k) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 k) hb
    calc _ = a * (cos (2 * π * (k : ℕ) / m) * x 0 + sin (2 * π * (k : ℕ) / m) * x 1)
            + b * (cos (2 * π * (k : ℕ) / m) * y 0 + sin (2 * π * (k : ℕ) / m) * y 1) := by ring
      _ ≤ a * inr m + b * inr m := add_le_add h1 h2
      _ = inr m := by rw [← add_mul, hab, one_mul]
  · rw [e]
    calc |a * x 2 + b * y 2| ≤ a * |x 2| + b * |y 2| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (L / 2) + b * (L / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = L / 2 := by rw [← add_mul, hab, one_mul]

/-- 角柱の頂点（角度 `(2j+1)π/m`・半径 `circR m`・高さ `±L/2`）の凸包は角柱に入る（逆向きは Lean に無い）。 -/
theorem convexHull_prismVert_subset {m : ℕ} (hm : 3 ≤ m) (L : ℝ) :
    convexHull ℝ {y : E3 | ∃ j : ℕ, y 0 = circR m * cos ((2 * j + 1) * (π / m)) ∧
      y 1 = circR m * sin ((2 * j + 1) * (π / m)) ∧ |y 2| = L / 2} ⊆ prism m L :=
  convexHull_min (by rintro y ⟨j, h0, h1, h2⟩; exact prism_vertex_mem hm j y h0 h1 h2)
    (convex_prism m L)

end

end PackLean.NS5L
