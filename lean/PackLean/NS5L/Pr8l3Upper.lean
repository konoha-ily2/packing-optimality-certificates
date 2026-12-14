import PackLean.NS5L.Pr3Upper
import PackLean.NS5L.Oct

/-!
# NS5L 段 4：pr8l3incub_n02 の上界（八角柱 辺 1・高さ 3 を 2 個、辺 `(4 + 3√2)/2` の立方体に入る、2026-12-06）

設計 `plan/NS5L_design.md` 28 節。NS5 の `θ* = 22.5°` は Lean の向きで回しなし（側面の法線が `±x`・`±y`・斜め）。

* 駒 1：`p ↦ p + T`、`T = (−t, −t, 0)`、`t = (2 + √2)/4 = (s* − K)/2`（`K = 1 + √2` は向かい合う側面の間の幅）。
  x・y の最小の側面が壁 `−s*/2` に乗る角。
* 駒 2：`p ↦ Rz(π) p − T`（八角柱は `p ↦ −Rz(π) p = (p₀, p₁, −p₂)` で自分に移るので、駒 1 の点対称の像）。
* 容器：`p₀ − t ∈ [−K/2 − t, K/2 − t] = [−s*/2, K − s*/2]`、`K ≤ s*`。z は `|p₂| ≤ 3/2 ≤ s*/2`。
* 分ける平面：法線 `n = (1, 1, 0)`。`n·(p + T) = p₀ + p₁ − 2t ≤ 0`（斜めの側面 1：`(√2/2)(p₀ + p₁) ≤ K/2`、
  `2t = √2·K/2`）。
-/

namespace PackLean.NS5L.Pr8l3Upper

open Real PackLean.Formal
open PackLean.NS5L.Pr3Upper
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one dot_add)
open PackLean.Formal.Polytope (dot)
open scoped Matrix Pointwise

noncomputable section

theorem sqrt2_sq' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- `inr 8 = (1 + √2)/2`。 -/
theorem inr8' : inr 8 = (1 + √2) / 2 := by
  have h2 := sqrt2_sq'
  have hp : (0 : ℝ) < √2 := by positivity
  rw [inr8_eq, div_eq_iff (by positivity)]
  linear_combination (-1 / 2 : ℝ) * h2

/-- 八角柱の側面のうち、上界で使う 5 枚と上下の面。 -/
theorem prism83_faces {p : E3} (hp : p ∈ prism 8 3) :
    p 0 ≤ (1 + √2) / 2 ∧ -p 0 ≤ (1 + √2) / 2 ∧ p 1 ≤ (1 + √2) / 2 ∧ -p 1 ≤ (1 + √2) / 2 ∧
      √2 / 2 * p 0 + √2 / 2 * p 1 ≤ (1 + √2) / 2 ∧ |p 2| ≤ 3 / 2 := by
  obtain ⟨hk, hz⟩ := hp
  have f : ∀ k : Fin 8, cos (((k : ℕ) : ℝ) * (π / 4)) * p 0 + sin (((k : ℕ) : ℝ) * (π / 4)) * p 1
      ≤ (1 + √2) / 2 := fun k => by
    have := hk k
    rwa [inr8', show 2 * π * ((k : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = ((k : ℕ) : ℝ) * (π / 4) by push_cast; ring]
      at this
  have k0 := f 0
  have k1 := f 1
  have k2 := f 2
  have k4 := f 4
  have k6 := f 6
  simp at k0 k1 k2 k4 k6
  rw [show (2 : ℝ) * (π / 4) = π / 2 by ring] at k2
  rw [show (4 : ℝ) * (π / 4) = π by ring] at k4
  rw [show (6 : ℝ) * (π / 4) = π / 2 + π by ring, cos_add_pi, sin_add_pi] at k6
  simp at k2 k4 k6
  refine ⟨k0, by linarith, k2, by linarith, k1, by norm_num at hz; exact hz⟩

/-- `Rz(π)`。 -/
def Rpi : M3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem Rpi_SO : Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rpi, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  · rw [Matrix.det_fin_three]; simp [Rpi]

theorem one_SO : (1 : M3) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := one_mem _

/-- 八角柱は `p ↦ −Rz(π) p = (p₀, p₁, −p₂)` で自分に移る。 -/
theorem neg_Rpi_mem {p : E3} (hp : p ∈ prism 8 3) : -mv Rpi p ∈ prism 8 3 := by
  obtain ⟨hk, hz⟩ := hp
  have e0 : (-mv Rpi p) 0 = p 0 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  have e1 : (-mv Rpi p) 1 = p 1 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  have e2 : (-mv Rpi p) 2 = -p 2 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  refine ⟨fun k => ?_, ?_⟩
  · rw [e0, e1]; exact hk k
  · rw [e2, abs_neg]; exact hz

/-- 並進 `T = (−t, −t, 0)`、`t = (2 + √2)/4`。 -/
def T8 : E3 := WithLp.toLp 2 ![-((2 + √2) / 4), -((2 + √2) / 4), 0]

/-- 分ける平面の法線。 -/
def n8 : E3 := WithLp.toLp 2 ![1, 1, 0]

theorem g1_apply (p : E3) (i : Fin 3) : (mv (1 : M3) p + T8) i = p i + T8 i := by
  rw [mv_one]; rfl

/-- **容器。** 駒 1 の点の座標はどれも `|·| ≤ s*/2`。 -/
theorem g1_bound {p : E3} (hp : p ∈ prism 8 3) (i : Fin 3) :
    |(mv (1 : M3) p + T8) i| ≤ (4 + 3 * √2) / 2 / 2 := by
  obtain ⟨a0, b0, a1, b1, -, hz⟩ := prism83_faces hp
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  rw [g1_apply]
  fin_cases i
  · show |p 0 + -((2 + √2) / 4)| ≤ (4 + 3 * √2) / 2 / 2
    rw [abs_le]; constructor <;> linarith
  · show |p 1 + -((2 + √2) / 4)| ≤ (4 + 3 * √2) / 2 / 2
    rw [abs_le]; constructor <;> linarith
  · show |p 2 + 0| ≤ (4 + 3 * √2) / 2 / 2
    obtain ⟨l2, -⟩ := sqrt2_bounds
    rw [add_zero]; linarith

theorem g1_plane {p : E3} (hp : p ∈ prism 8 3) : dot n8 (mv (1 : M3) p + T8) ≤ 0 := by
  obtain ⟨-, -, -, -, d, -⟩ := prism83_faces hp
  have h2 := sqrt2_sq'
  have e : dot n8 (mv (1 : M3) p + T8) = p 0 + p 1 - (2 + √2) / 2 := by
    rw [mv_one]; simp [dot, n8, T8, Fin.sum_univ_three]; ring
  rw [e]
  have hs : 0 < √2 := by positivity
  -- `√2·(√2/2)(p₀ + p₁) ≤ √2 (1 + √2)/2` で、左は `p₀ + p₁`、右は `(2 + √2)/2`
  have := mul_le_mul_of_nonneg_left d hs.le
  nlinarith

theorem n8_ne : n8 ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 0) h
  simp [n8] at this

/-- **pr8l3incub_n02 の上界。** 八角柱（辺 1・高さ 3）2 個は辺 `(4 + 3√2)/2` の立方体に入る（回転と並進だけ）。 -/
theorem pr8l3_fits : Fits (prism 8 3) cube 2 ((4 + 3 * √2) / 2) := by
  have hs : (0 : ℝ) < (4 + 3 * √2) / 2 := by positivity
  have hA2 : (1 : M3) * Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mul_mem one_SO Rpi_SO
  let g1 : Motion := UpperG.place (1 : M3) (UpperG.orth_of_SO one_SO) T8
  let g2 : Motion := UpperG.place ((1 : M3) * Rpi) (UpperG.orth_of_SO hA2) (-T8)
  have hg1 : ∀ p, g1 p = mv (1 : M3) p + T8 := fun p => UpperG.place_apply _ _ _ _
  have hg2 : ∀ p, g2 p = -(mv (1 : M3) (-mv Rpi p) + T8) := fun p => by
    rw [UpperG.place_apply, mv_mul, mv_neg', neg_add, neg_neg]
  refine ⟨![g1, g2], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper one_SO _
    · exact UpperG.place_proper hA2 _
  · fin_cases i
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g1 p) j| ≤ (4 + 3 * √2) / 2 / 2
      rw [hg1]
      exact g1_bound hp j
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g2 p) j| ≤ (4 + 3 * √2) / 2 / 2
      rw [hg2, PiLp.neg_apply, abs_neg]
      exact g1_bound (neg_Rpi_mem hp) j
  · have hlo : ∀ q ∈ g1 '' prism 8 3, dot n8 q ≤ 0 := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg1]
      exact g1_plane hp
    have hhi : ∀ q ∈ g2 '' prism 8 3, 0 ≤ dot n8 q := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg2, UpperG.dot_neg_right]
      have := g1_plane (neg_Rpi_mem hp)
      linarith
    have hd := UpperG.disjoint_of_plane n8_ne _ _ hlo hhi
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L.Pr8l3Upper
