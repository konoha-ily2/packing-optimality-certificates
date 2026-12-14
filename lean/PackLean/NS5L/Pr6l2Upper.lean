import PackLean.NS5L.Pr3l1Upper
import PackLean.NS5L.CapHex

/-!
# NS5L 段 4：pr6l2incub_n02 の上界（六角柱 辺 1・高さ 2 を 2 個、辺 `(√2 + 2√6)/2` の立方体に入る、2026-12-06）

設計 `plan/NS5L_design.md` 30 節（29 節の pr6l3 の写し）。pr3（`Pr3l1Upper`）と同じ `R* = Rz(−45°)`（`A45`）と分ける平面（法線 `n45`）。

* 駒 1：`p ↦ A p + T`、`A = Rz(−45°)`、`T = (−√6/4, √6/4, 0)`。
  `(Ap + T)₀ = (√2/2)(p₀ + p₁ − √3/2)`・`(Ap + T)₁ = (√2/2)(p₁ − p₀ + √3/2)`。六角形の上で
  `|p₀ ± p₁| ≤ (√3 + 1)/2`（側面 2 枚の和、`sum_le`）なので `|·| ≤ (√2/2)(2√3 + 1)/2 = s*/2`（ちょうど）。
  z は `|p₂| ≤ 1 ≤ s*/2`（`√2 + 2√6 ≥ 6`）。
* 駒 2：`p ↦ A·Rz(π) p − T`（六角柱は `p ↦ −Rz(π) p = (p₀, p₁, −p₂)` で自分に移るので、駒 1 の点対称の像）。
* 分ける平面：法線 `n = A (1, 0, 0) = (√2/2, −√2/2, 0)`。`n·(Ap + T) = p₀ − √3/2 ≤ 0`（側面 0）。
-/

namespace PackLean.NS5L.Pr6l2Upper

open Real PackLean.Formal
open PackLean.NS5L.Pr3Upper (mv_neg')
open PackLean.NS5L.Pr3l1Upper (A45 n45 A45_SO n45_ne sqrt2_sq' sqrt6_eq)
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one dot_add)
open PackLean.Formal.Polytope (dot)
open scoped Matrix Pointwise

noncomputable section

theorem sqrt3_sq'' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- 六角柱の側面 6 枚と上下の面（`(cos, sin)(kπ/3)`）。 -/
theorem prism62_faces {p : E3} (hp : p ∈ prism 6 2) :
    p 0 ≤ √3 / 2 ∧ -p 0 ≤ √3 / 2 ∧
      p 0 / 2 + √3 / 2 * p 1 ≤ √3 / 2 ∧ -p 0 / 2 + √3 / 2 * p 1 ≤ √3 / 2 ∧
      -p 0 / 2 + √3 / 2 * -p 1 ≤ √3 / 2 ∧ p 0 / 2 + √3 / 2 * -p 1 ≤ √3 / 2 ∧ |p 2| ≤ 1 := by
  obtain ⟨hk, hz⟩ := hp
  have f : ∀ k : Fin 6, cos (((k : ℕ) : ℝ) * (π / 3)) * p 0 + sin (((k : ℕ) : ℝ) * (π / 3)) * p 1
      ≤ √3 / 2 := fun k => by
    have := hk k
    rwa [inr6, show 2 * π * ((k : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = ((k : ℕ) : ℝ) * (π / 3) by push_cast; ring]
      at this
  have k0 := f 0
  have k1 := f 1
  have k2 := f 2
  have k3 := f 3
  have k4 := f 4
  have k5 := f 5
  simp at k0 k1 k2 k3 k4 k5
  rw [show (2 : ℝ) * (π / 3) = π - π / 3 by ring, cos_pi_sub, sin_pi_sub] at k2
  rw [show (3 : ℝ) * (π / 3) = π by ring] at k3
  rw [show (4 : ℝ) * (π / 3) = π / 3 + π by ring, cos_add_pi, sin_add_pi] at k4
  rw [show (5 : ℝ) * (π / 3) = 2 * π - π / 3 by ring, cos_two_pi_sub, sin_two_pi_sub] at k5
  simp at k2 k3 k4 k5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  norm_num at hz; exact hz

/-- 側面 2 枚（法線 `(1, 0)` と `(1/2, √3/2)`）から `u + v ≤ (√3 + 1)/2`。 -/
theorem sum_le {u v : ℝ} (h0 : u ≤ √3 / 2) (h1 : u / 2 + √3 / 2 * v ≤ √3 / 2) : u + v ≤ (√3 + 1) / 2 := by
  have h3 := sqrt3_sq''
  have hp : (0 : ℝ) < √3 := by positivity
  have hs : (1 : ℝ) ≤ √3 := by nlinarith
  have a := mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ √3 - 1)
  have key : √3 * (u + v - (√3 + 1) / 2) ≤ 0 := by nlinarith
  by_contra hc
  push_neg at hc
  have := mul_pos hp (by linarith : 0 < u + v - (√3 + 1) / 2)
  linarith

/-- 駒 1 の並進 `T = (−√6/4, √6/4, 0)`。 -/
def Tr6 : E3 := WithLp.toLp 2 ![-(√2 * √3 / 4), √2 * √3 / 4, 0]

theorem c6_0 (p : E3) : (mv A45 p + Tr6) 0 = √2 / 2 * (p 0 + p 1 - √3 / 2) := by
  simp [A45, Tr6, mv_apply, Fin.sum_univ_three]; ring

theorem c6_1 (p : E3) : (mv A45 p + Tr6) 1 = √2 / 2 * (p 1 - p 0 + √3 / 2) := by
  simp [A45, Tr6, mv_apply, Fin.sum_univ_three]; ring

theorem c6_2 (p : E3) : (mv A45 p + Tr6) 2 = p 2 := by
  simp [A45, Tr6, mv_apply, Fin.sum_univ_three]

/-- `|(√2/2)·X| ≤ s*/2` を `|X| ≤ (2√3 + 1)/2` から。 -/
theorem half_bd {X : ℝ} (h : |X| ≤ (2 * √3 + 1) / 2) : |√2 / 2 * X| ≤ (√2 + 2 * √6) / 2 / 2 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2 / 2), sqrt6_eq]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ √2 / 2)
  have e : √2 / 2 * ((2 * √3 + 1) / 2) = (√2 + 2 * (√2 * √3)) / 2 / 2 := by ring
  linarith

/-- **容器。** 駒 1 の点の座標はどれも `|·| ≤ s*/2`。 -/
theorem bound6 {p : E3} (hp : p ∈ prism 6 2) (i : Fin 3) :
    |(mv A45 p + Tr6) i| ≤ (√2 + 2 * √6) / 2 / 2 := by
  have hp3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  obtain ⟨f0, f3, f1, f2, f4, f5, hz⟩ := prism62_faces hp
  fin_cases i
  · change |(mv A45 p + Tr6) 0| ≤ (√2 + 2 * √6) / 2 / 2
    rw [c6_0]
    apply half_bd
    have a := sum_le f0 f1
    have b := sum_le f3 (by linarith : -p 0 / 2 + √3 / 2 * -p 1 ≤ √3 / 2)
    rw [abs_le]; constructor <;> linarith
  · change |(mv A45 p + Tr6) 1| ≤ (√2 + 2 * √6) / 2 / 2
    rw [c6_1]
    apply half_bd
    have a := sum_le f3 f2
    have b := sum_le f0 f5
    rw [abs_le]; constructor <;> linarith
  · change |(mv A45 p + Tr6) 2| ≤ (√2 + 2 * √6) / 2 / 2
    rw [c6_2]
    have l2 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have l6 : (12 / 5 : ℝ) ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith

theorem plane6 {p : E3} (hp : p ∈ prism 6 2) : dot n45 (mv A45 p + Tr6) ≤ 0 := by
  have h := sqrt2_sq'
  obtain ⟨h0, -⟩ := prism62_faces hp
  have e : dot n45 (mv A45 p + Tr6) = √2 ^ 2 / 2 * (p 0 - √3 / 2) := by
    rw [show dot n45 (mv A45 p + Tr6) = √2 / 2 * (mv A45 p + Tr6) 0 + -(√2 / 2) * (mv A45 p + Tr6) 1 from ?_,
      c6_0, c6_1]
    · ring
    · simp [dot, n45, Fin.sum_univ_three]
  rw [e, h]
  linarith

/-- `Rz(π)`。 -/
def Rpi : M3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem Rpi_SO : Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rpi, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  · rw [Matrix.det_fin_three]; simp [Rpi]

/-- 六角柱は `p ↦ −Rz(π) p = (p₀, p₁, −p₂)` で自分に移る。 -/
theorem neg_Rpi_mem {p : E3} (hp : p ∈ prism 6 2) : -mv Rpi p ∈ prism 6 2 := by
  obtain ⟨hk, hz⟩ := hp
  have e0 : (-mv Rpi p) 0 = p 0 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  have e1 : (-mv Rpi p) 1 = p 1 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  have e2 : (-mv Rpi p) 2 = -p 2 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  refine ⟨fun k => ?_, ?_⟩
  · rw [e0, e1]; exact hk k
  · rw [e2, abs_neg]; exact hz

/-- **pr6l2incub_n02 の上界。** 六角柱（辺 1・高さ 2）2 個は辺 `(√2 + 2√6)/2` の立方体に入る（回転と並進だけ）。 -/
theorem pr6l2_fits : Fits (prism 6 2) cube 2 ((√2 + 2 * √6) / 2) := by
  have hs : (0 : ℝ) < (√2 + 2 * √6) / 2 := by positivity
  have hA2 : A45 * Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mul_mem A45_SO Rpi_SO
  let g1 : Motion := UpperG.place A45 (UpperG.orth_of_SO A45_SO) Tr6
  let g2 : Motion := UpperG.place (A45 * Rpi) (UpperG.orth_of_SO hA2) (-Tr6)
  have hg1 : ∀ p, g1 p = mv A45 p + Tr6 := fun p => UpperG.place_apply _ _ _ _
  have hg2 : ∀ p, g2 p = -(mv A45 (-mv Rpi p) + Tr6) := fun p => by
    rw [UpperG.place_apply, mv_mul, mv_neg', neg_add, neg_neg]
  refine ⟨![g1, g2], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper A45_SO _
    · exact UpperG.place_proper hA2 _
  · fin_cases i
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g1 p) j| ≤ (√2 + 2 * √6) / 2 / 2
      rw [hg1]
      exact bound6 hp j
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g2 p) j| ≤ (√2 + 2 * √6) / 2 / 2
      rw [hg2, PiLp.neg_apply, abs_neg]
      exact bound6 (neg_Rpi_mem hp) j
  · have hlo : ∀ q ∈ g1 '' prism 6 2, dot n45 q ≤ 0 := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg1]
      exact plane6 hp
    have hhi : ∀ q ∈ g2 '' prism 6 2, 0 ≤ dot n45 q := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg2, UpperG.dot_neg_right]
      have := plane6 (neg_Rpi_mem hp)
      linarith
    have hd := UpperG.disjoint_of_plane n45_ne _ _ hlo hhi
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L.Pr6l2Upper
