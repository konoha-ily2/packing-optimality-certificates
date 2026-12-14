import PackLean.NS5L.Ap12PlateauUpper
import PackLean.NS5L.Pr5Upper

/-!
# NS5L 段 6：台地 pr5l3incub_n03 の上界（正五角柱・高さ 3 を 3 個、辺 3 の立方体、2026-12-06、NS5Lpu）

設計 `plan/NS5L_design.md` 27.5 の 2、配置は `pp/newsolids/opt2/README.md` 5.10
（`plateau_upper.py` の `pr5l3`）。

* 3 個とも軸を `z` にそろえる（長さ 3 = 辺、`|y₂| ≤ 3/2`）。断面は辺 1 の正五角形 3 個を辺 3 の正方形に置く。
* 回しは `z` 軸のまわりの Cayley の有理数（`tan(a/2) = 0, −4/25, 4/25`、`cos = 609/641`、`sin = ∓200/641`）、
  中心は有理数（README 5.10 と同じ）。README の角は頂点 `72°k` の五角形の向きなので、Lean の駒（頂点
  `36° + 72°j`）では `36°` 引いた角にし、`tan` を 2 桁に丸め直した（余裕は壁 0.028、組 0.014 以上、
  `fractions` で確かめた）。
* 五角形の頂点の座標は区間で（`pv5`：`R = circR 5 ∈ [0.8506, 0.8507]`、`inr 5 ∈ [0.68808, 0.69]`、√5）。
  凸包（`prism_eq_convexHull`）で駒全体へ。組は有理数の法線（五角形の辺の法線を 4 桁に丸めたもの）と
  ずらした平面（`Ap12Plateau.disjoint_of_plane_off`）で分ける。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace Pr5l3Plateau

/-! ## 五角形の頂点の区間 -/

theorem sin5_bounds : 58778 / 100000 ≤ sin (π / 5) ∧ sin (π / 5) ≤ 5878 / 10000 := by
  have hs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsq := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at hsq
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

theorem Rsin5 : circR 5 * sin (π / 5) = 1 / 2 := by
  have := circR_sin (m := 5) (by norm_num)
  simpa using this

theorem Rcos5 : circR 5 * cos (π / 5) = inr 5 := by
  have := circR_mul_cos (m := 5) (by norm_num)
  simpa using this

theorem R5_bounds : 8506 / 10000 ≤ circR 5 ∧ circR 5 ≤ 8507 / 10000 := by
  obtain ⟨a, b⟩ := sin5_bounds
  have h := Rsin5
  have hR : 0 ≤ circR 5 := circR_nonneg (by norm_num)
  constructor <;> nlinarith

/-- **頂点の区間。** `prismV 5 3` の点は 5 つの頂点のどれかで、その座標は次の区間に入る。 -/
theorem pv5 {y : E3} (hy : y ∈ prismV 5 3) :
    |y 2| ≤ 3 / 2 ∧
    ((68808 / 100000 ≤ y 0 ∧ y 0 ≤ 69 / 100 ∧ 1 / 2 ≤ y 1 ∧ y 1 ≤ 1 / 2) ∨
     (-26289 / 100000 ≤ y 0 ∧ y 0 ≤ -26283 / 100000 ∧ 80900 / 100000 ≤ y 1 ∧ y 1 ≤ 80903 / 100000) ∨
     (-8507 / 10000 ≤ y 0 ∧ y 0 ≤ -8506 / 10000 ∧ 0 ≤ y 1 ∧ y 1 ≤ 0) ∨
     (-26289 / 100000 ≤ y 0 ∧ y 0 ≤ -26283 / 100000 ∧
        -80903 / 100000 ≤ y 1 ∧ y 1 ≤ -80900 / 100000) ∨
     (68808 / 100000 ≤ y 0 ∧ y 0 ≤ 69 / 100 ∧ -1 / 2 ≤ y 1 ∧ y 1 ≤ -1 / 2)) := by
  obtain ⟨j, h0, h1, h2⟩ := hy
  refine ⟨by rw [h2], ?_⟩
  have e : (2 * (j : ℝ) + 1) * (π / ((5 : ℕ) : ℝ)) =
      (2 * ((j % 5 : ℕ) : ℝ) + 1) * (π / 5) + ((j / 5 : ℕ) : ℝ) * (2 * π) := by
    have hj := Nat.mod_add_div j 5
    conv_lhs => rw [← hj]
    push_cast; ring
  obtain ⟨r, hr5, hc, hs⟩ : ∃ r : ℕ, r < 5 ∧ y 0 = circR 5 * cos ((2 * (r : ℝ) + 1) * (π / 5)) ∧
      y 1 = circR 5 * sin ((2 * (r : ℝ) + 1) * (π / 5)) :=
    ⟨j % 5, Nat.mod_lt _ (by norm_num), by rw [h0, e, cos_add_nat_mul_two_pi],
      by rw [h1, e, sin_add_nat_mul_two_pi]⟩
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  obtain ⟨Rl, Ru⟩ := R5_bounds
  have hRs := Rsin5
  have hRc := Rcos5
  have il := inr5_ge
  have iu := inr5_le
  have c2 := cos_2pi5
  have c1 := cos_pi_div_five
  have s2 : circR 5 * sin (2 * π / 5) = (1 + √5) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, sin_two_mul, ← c1]
    linear_combination 2 * cos (π / 5) * hRs
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [show (2 * ((0 : ℕ) : ℝ) + 1) * (π / 5) = π / 5 by push_cast; ring] at hc hs
    left; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [show (2 * ((1 : ℕ) : ℝ) + 1) * (π / 5) = π - 2 * π / 5 by push_cast; ring] at hc hs
    rw [cos_pi_sub, c2] at hc
    rw [sin_pi_sub] at hs
    right; left
    refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩
  · rw [show (2 * ((2 : ℕ) : ℝ) + 1) * (π / 5) = π by push_cast; ring] at hc hs
    rw [cos_pi] at hc
    rw [sin_pi] at hs
    right; right; left
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [show (2 * ((3 : ℕ) : ℝ) + 1) * (π / 5) = 2 * π / 5 + π by push_cast; ring] at hc hs
    rw [cos_add_pi, c2] at hc
    rw [sin_add_pi] at hs
    right; right; right; left
    refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩
  · rw [show (2 * ((4 : ℕ) : ℝ) + 1) * (π / 5) = 2 * π - π / 5 by push_cast; ring] at hc hs
    rw [cos_two_pi_sub] at hc
    rw [sin_two_pi_sub] at hs
    right; right; right; right
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 平面の一次式 `a y₀ + b y₁ ≤ M` は、頂点で成り立てば駒全体で成り立つ。 -/
theorem hull_lin5 {a b M : ℝ} (h : ∀ v ∈ prismV 5 3, a * v 0 + b * v 1 ≤ M) :
    ∀ y ∈ prism 5 3, a * y 0 + b * y 1 ≤ M := by
  rw [prism_eq_convexHull (by norm_num)]
  have hlin : IsLinearMap ℝ (fun y : E3 => a * y 0 + b * y 1) :=
    ⟨fun x y => by simp only [PiLp.add_apply]; ring,
      fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩
  intro y hy
  exact convexHull_min (fun v hv => h v hv) (convex_halfSpace_le hlin M) hy

/-- 頂点の区間から一次式の上界を確かめる手。 -/
macro "vchk" : tactic =>
  `(tactic| (intro v hv
             rcases (pv5 hv).2 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
               ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> norm_num <;> linarith))

/-! ## 置き方（`z` 軸のまわりの回しと水平の並進） -/

/-- `z` 軸のまわりの回し。 -/
def rz (C S : ℝ) : M3 := !![C, -S, 0; S, C, 0; 0, 0, 1]

set_option linter.flexible false in -- 成分ごとの simp のあと ring1 か linear_combination（apQ_orth と同じ形）
theorem rz_orth {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) : (rz C S)ᵀ * rz C S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rz, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem rz_SO {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) : rz C S ∈ SO3 := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 (rz_orth h), ?_⟩
  rw [Matrix.det_fin_three]
  simp [rz]
  linear_combination h

/-- 置き方 `x ↦ rz C S x + (cx, cy, 0)`。 -/
def gq (C S cx cy : ℝ) (h : C ^ 2 + S ^ 2 = 1) : Motion :=
  UpperG.place (rz C S) (rz_orth h) (WithLp.toLp 2 ![cx, cy, 0])

theorem gq_apply {C S cx cy : ℝ} (h : C ^ 2 + S ^ 2 = 1) (y : E3) :
    gq C S cx cy h y 0 = C * y 0 + -S * y 1 + cx ∧
    gq C S cx cy h y 1 = S * y 0 + C * y 1 + cy ∧
    gq C S cx cy h y 2 = y 2 := by
  simp [gq, UpperG.place_apply, rz, Fin.sum_univ_three]

/-- 壁：4 本の一次式が頂点で成り立てば、駒は辺 3 の立方体に入る。 -/
theorem gq_image {C S cx cy : ℝ} (h : C ^ 2 + S ^ 2 = 1)
    (h1 : ∀ v ∈ prismV 5 3, C * v 0 + -S * v 1 ≤ 3 / 2 - cx)
    (h2 : ∀ v ∈ prismV 5 3, -C * v 0 + S * v 1 ≤ 3 / 2 + cx)
    (h3 : ∀ v ∈ prismV 5 3, S * v 0 + C * v 1 ≤ 3 / 2 - cy)
    (h4 : ∀ v ∈ prismV 5 3, -S * v 0 + -C * v 1 ≤ 3 / 2 + cy) :
    gq C S cx cy h '' prism 5 3 ⊆ (3 : ℝ) • cube := by
  rintro _ ⟨y, hy, rfl⟩
  apply mem_smul_cube (by norm_num)
  obtain ⟨g0, g1, g2⟩ := gq_apply h y
  have k1 := hull_lin5 h1 y hy
  have k2 := hull_lin5 h2 y hy
  have k3 := hull_lin5 h3 y hy
  have k4 := hull_lin5 h4 y hy
  intro i
  fin_cases i
  · change |gq C S cx cy h y 0| ≤ 3 / 2
    rw [g0, abs_le]; constructor <;> linarith
  · change |gq C S cx cy h y 1| ≤ 3 / 2
    rw [g1, abs_le]; constructor <;> linarith
  · change |gq C S cx cy h y 2| ≤ 3 / 2
    rw [g2]; exact hy.2.trans (by norm_num)

/-- 法線 `(u₀, u₁, 0)`。 -/
def nu (u0 u1 : ℝ) : E3 := WithLp.toLp 2 ![u0, u1, 0]

theorem dot_nu (u0 u1 : ℝ) (p : E3) : Polytope.dot (nu u0 u1) p = u0 * p 0 + u1 * p 1 := by
  simp [Polytope.dot, nu, Fin.sum_univ_three]

/-- 組：駒 A は `u · p ≤ d`、駒 B は `u · p ≥ d`（頂点で確かめる）。 -/
theorem gq_disj {CA SA ax ay CB SB bx by_ u0 u1 d : ℝ} (hA : CA ^ 2 + SA ^ 2 = 1)
    (hB : CB ^ 2 + SB ^ 2 = 1) (hu : u0 ≠ 0)
    (h1 : ∀ v ∈ prismV 5 3, (u0 * CA + u1 * SA) * v 0 + (-u0 * SA + u1 * CA) * v 1 ≤
      d - u0 * ax - u1 * ay)
    (h2 : ∀ v ∈ prismV 5 3, -(u0 * CB + u1 * SB) * v 0 + -(-u0 * SB + u1 * CB) * v 1 ≤
      -(d - u0 * bx - u1 * by_)) :
    Disjoint (interior (gq CA SA ax ay hA '' prism 5 3))
      (interior (gq CB SB bx by_ hB '' prism 5 3)) := by
  have hne : nu u0 u1 ≠ 0 := by
    intro h
    have := congrArg (fun v : E3 => v 0) h
    simp only [nu, Fin.isValue, PiLp.zero_apply] at this
    exact hu (by simpa using this)
  refine Ap12Plateau.disjoint_of_plane_off hne (d := d) _ _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [dot_nu]
    obtain ⟨g0, g1, -⟩ := gq_apply hA y
    rw [g0, g1]
    have := hull_lin5 h1 y hy
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    rw [dot_nu]
    obtain ⟨g0, g1, -⟩ := gq_apply hB y
    rw [g0, g1]
    have := hull_lin5 h2 y hy
    linarith

/-! ## 3 個の配置 -/

theorem c0 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
theorem c1 : (609 / 641 : ℝ) ^ 2 + (-200 / 641) ^ 2 = 1 := by norm_num
theorem c2 : (609 / 641 : ℝ) ^ 2 + (200 / 641) ^ 2 = 1 := by norm_num

/-- 駒 1：回しなし、中心 `(3907/5000, 167/1000)`。 -/
def g0 : Motion := gq 1 0 (3907 / 5000) (167 / 1000) c0
/-- 駒 2：`tan(a/2) = −4/25`、中心 `(−261/625, −1951/2500)`。 -/
def g1 : Motion := gq (609 / 641) (-200 / 641) (-261 / 625) (-1951 / 2500) c1
/-- 駒 3：`tan(a/2) = 4/25`、中心 `(−1651/2500, 3907/5000)`。 -/
def g2 : Motion := gq (609 / 641) (200 / 641) (-1651 / 2500) (3907 / 5000) c2

theorem g0_image : g0 '' prism 5 3 ⊆ (3 : ℝ) • cube :=
  gq_image c0 (by vchk) (by vchk) (by vchk) (by vchk)
theorem g1_image : g1 '' prism 5 3 ⊆ (3 : ℝ) • cube :=
  gq_image c1 (by vchk) (by vchk) (by vchk) (by vchk)
theorem g2_image : g2 '' prism 5 3 ⊆ (3 : ℝ) • cube :=
  gq_image c2 (by vchk) (by vchk) (by vchk) (by vchk)

theorem d01 : Disjoint (interior (g0 '' prism 5 3)) (interior (g1 '' prism 5 3)) :=
  gq_disj (u0 := -8089 / 10000) (u1 := -147 / 250) (d := -17 / 625) c0 c1 (by norm_num)
    (by vchk) (by vchk)
theorem d02 : Disjoint (interior (g0 '' prism 5 3)) (interior (g2 '' prism 5 3)) :=
  gq_disj (u0 := -8091 / 10000) (u1 := 1469 / 2500) (d := 423 / 2500) c0 c2 (by norm_num)
    (by vchk) (by vchk)
theorem d12 : Disjoint (interior (g1 '' prism 5 3)) (interior (g2 '' prism 5 3)) :=
  gq_disj (u0 := -5861 / 10000) (u1 := 8103 / 10000) (d := 3153 / 10000) c1 c2 (by norm_num)
    (by vchk) (by vchk)

end Pr5l3Plateau

open Pr5l3Plateau in
/-- **pr5l3incub_n03 の上界：** 高さ 3 の正五角柱 3 個が辺 3 の立方体に入る。 -/
theorem pr5l3incub_n03_upper : Fits (prism 5 3) cube 3 3 := by
  refine ⟨![g0, g1, g2], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper (rz_SO c0) _
    · exact UpperG.place_proper (rz_SO c1) _
    · exact UpperG.place_proper (rz_SO c2) _
  · fin_cases i
    · exact g0_image
    · exact g1_image
    · exact g2_image
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact d01 | exact d02 | exact d12
      | exact d01.symm | exact d02.symm | exact d12.symm

end

end PackLean.NS5L
