import PackLean.NS5L.Pr3l1Upper
import PackLean.NS5L.Pent5

/-!
# NS5L 段 5：pr5l15incub_n02 の上界（五角柱 辺 1・高さ 3/2 を 2 個、辺 `s*` の立方体に入る、2026-12-07 夜、pr5l2 からの写し）

設計 `plan/NS5L_design.md` 38 節（37 節の pr5l2 の写し）。`R* = Rz(−36°)`（`A5`）、分ける平面の法線 `n = A (1, 0, 0) = (cos 36°, −sin 36°, 0)`。
数は `ℚ(√5, w)`（`w = tan 18°`、`Pent5.lean`）で、等式は `5w² = 5 − 2√5`・`√5² = 5` の倍の和（係数は作業用の sympy の割り算）。

* 駒 1：`p ↦ A p + T`、`T = −(K/2)·n + λ·τ`（`τ = (sin 36°, cos 36°, 0)`、`K = 2·inr 5`、`λ = 15P/4 − 5√5/4 + 35w/4 − 11/4 ≈ 0.0225`）。
  `x = (Ap + T)₀`：下は側面 3（`c p₀ + s p₁ ≥ −K/2`）で `x ≥ −s*/2`（ちょうど）、上は側面 0 と 1 の `(√5 − 1)/2` 倍の和で余裕 0.92。
  `y = (Ap + T)₁`：上は側面 1 の `w` 倍と側面 2 の `(P + 3w)/2` 倍の和で `y ≤ s*/2`（ちょうど）、下は側面 4 と 0 で余裕 0.85。
  z は `|p₂| ≤ 3/4 ≤ s*/2`。
* 駒 2：駒 1 の点対称の像 `p ↦ −(A(−Rz(π) p) + T)`（五角柱は `p ↦ −Rz(π) p = (p₀, p₁, −p₂)` で自分に移る）。
* 分ける平面：`n·(Ap + T) = p₀ − K/2 ≤ 0`（側面 0）。
-/

namespace PackLean.NS5L.Pr5l15Upper

open Real PackLean.Formal
open PackLean.NS5L.Pr3Upper (mv_neg')
open PackLean.NS5L.P5 (Wc Pc Kc S5)
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one dot_add)
open PackLean.Formal.Polytope (dot)
open scoped Matrix Pointwise

noncomputable section

/-- `cos 36°`。 -/
def cc : ℝ := (1 + √5) / 4

/-- `sin 36°`。 -/
def ss : ℝ := (5 * Wc + Pc) / 4

/-- 面に沿うずれ `λ`。 -/
def lam : ℝ := 15 * Pc / 4 - 5 * √5 / 4 + 35 * Wc / 4 - 11 / 4

theorem cs1 : cc ^ 2 + ss ^ 2 = 1 := by
  have h5 := P5.h5
  have hW := P5.hW
  simp only [cc, ss, lam, Kc, Pc, S5]
  linear_combination (√5^2/80 + √5/8 + 5/16) * hW + (-√5/40 - 1/8) * h5

/-- `Rz(−36°)`。 -/
def A5 : M3 := !![cc, ss, 0; -ss, cc, 0; 0, 0, 1]

/-- 駒 1 の並進。 -/
def Tr5 : E3 := WithLp.toLp 2 ![-(Kc / 2 * cc) + lam * ss, Kc / 2 * ss + lam * cc, 0]

/-- 分ける平面の法線。 -/
def n5 : E3 := WithLp.toLp 2 ![cc, -ss, 0]

theorem A5_orth : A5ᵀ * A5 = 1 := by
  have h := cs1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A5, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
    first | linear_combination h | ring1

theorem A5_SO : A5 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := cs1
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 A5_orth, ?_⟩
  rw [Matrix.det_fin_three]
  simp [A5]
  first | linear_combination h | nlinarith

theorem n5_ne : n5 ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 0) h
  have hp : (0 : ℝ) < √5 := by positivity
  simp [n5, cc] at this
  linarith

theorem c5_0 (p : E3) : (mv A5 p + Tr5) 0 = cc * p 0 + ss * p 1 - Kc / 2 * cc + lam * ss := by
  simp [A5, Tr5, mv_apply, Fin.sum_univ_three]; ring

theorem c5_1 (p : E3) : (mv A5 p + Tr5) 1 = -ss * p 0 + cc * p 1 + Kc / 2 * ss + lam * cc := by
  simp [A5, Tr5, mv_apply, Fin.sum_univ_three]; ring

theorem c5_2 (p : E3) : (mv A5 p + Tr5) 2 = p 2 := by
  simp [A5, Tr5, mv_apply, Fin.sum_univ_three]

/-- 五角柱の側面 5 枚（`Pc` を開いた形）。 -/
theorem faces {p : E3} (hp : p ∈ prism 5 (3 / 2)) :
    p 0 ≤ (2 * Wc + √5 * Wc) / 2 ∧
      (√5 - 1) / 4 * p 0 + (5 * Wc + 3 * (√5 * Wc)) / 4 * p 1 ≤ (2 * Wc + √5 * Wc) / 2 ∧
      -(1 + √5) / 4 * p 0 + (5 * Wc + √5 * Wc) / 4 * p 1 ≤ (2 * Wc + √5 * Wc) / 2 ∧
      -(1 + √5) / 4 * p 0 - (5 * Wc + √5 * Wc) / 4 * p 1 ≤ (2 * Wc + √5 * Wc) / 2 ∧
      (√5 - 1) / 4 * p 0 - (5 * Wc + 3 * (√5 * Wc)) / 4 * p 1 ≤ (2 * Wc + √5 * Wc) / 2 ∧ |p 2| ≤ 3 / 4 := by
  obtain ⟨f0, f1, f2, f3, f4, hz⟩ := P5.prism5_faces hp
  simp only [Kc, Pc] at f0 f1 f2 f3 f4
  exact ⟨f0, f1, f2, f3, f4, by rw [show (3 : ℝ) / 4 = 3 / 2 / 2 by norm_num]; exact hz⟩

set_option maxHeartbeats 1000000 in
/-- **容器。** 駒 1 の点の座標はどれも `|·| ≤ s*/2`。 -/
theorem bound5 {p : E3} (hp : p ∈ prism 5 (3 / 2)) (i : Fin 3) : |(mv A5 p + Tr5) i| ≤ S5 / 2 := by
  have h5 := P5.h5
  have hW := P5.hW
  obtain ⟨r1, r2, w1, w2, q1, q2⟩ := P5.bnd
  simp only [Pc] at q1 q2
  have hw0 : (0 : ℝ) ≤ Wc := by linarith
  have hr0 : (0 : ℝ) ≤ (√5 - 1) / 2 := by linarith
  have hq0 : (0 : ℝ) ≤ √5 * Wc / 2 + 3 * Wc / 2 := by linarith
  obtain ⟨f0, f1, f2, f3, f4, hz⟩ := faces hp
  fin_cases i
  · change |(mv A5 p + Tr5) 0| ≤ S5 / 2
    rw [c5_0, abs_le]
    constructor
    · have e : (cc * p 0 + ss * p 1 - Kc / 2 * cc + lam * ss) + S5 / 2 = ((2 * Wc + √5 * Wc) / 2 - (-(1 + √5) / 4 * p 0 - (5 * Wc + √5 * Wc) / 4 * p 1)) := by
        simp only [cc, ss, lam, Kc, Pc, S5]
        linear_combination (3*√5^2/16 + 11*√5/8 + 35/16) * hW + (-3*√5/8 - 7*Wc/16 - 29/16) * h5
      linarith
    · have e : S5 / 2 - (cc * p 0 + ss * p 1 - Kc / 2 * cc + lam * ss) = (√5 - 1) / 2 * ((2 * Wc + √5 * Wc) / 2 - p 0) + (√5 - 1) / 2 * ((2 * Wc + √5 * Wc) / 2 - ((√5 - 1) / 4 * p 0 + (5 * Wc + 3 * (√5 * Wc)) / 4 * p 1))
          + (21*√5*Wc/4 - 5*√5/4 + 45*Wc/4 - 15/4) := by
        simp only [cc, ss, lam, Kc, Pc, S5]
        linear_combination (-3*√5^2/16 - 11*√5/8 - 35/16) * hW + (p 0/8 + 3*p 1*Wc/8 + 3*√5/8 - Wc/16 + 29/16) * h5
      have a := mul_nonneg hr0 (sub_nonneg.2 f0)
      have b := mul_nonneg hr0 (sub_nonneg.2 f1)
      have c : (0 : ℝ) ≤ 21*√5*Wc/4 - 5*√5/4 + 45*Wc/4 - 15/4 := by linarith
      linarith
  · change |(mv A5 p + Tr5) 1| ≤ S5 / 2
    rw [c5_1, abs_le]
    constructor
    · have e : (-ss * p 0 + cc * p 1 + Kc / 2 * ss + lam * cc) + S5 / 2 = (√5 * Wc / 2 + 3 * Wc / 2) * ((2 * Wc + √5 * Wc) / 2 - ((√5 - 1) / 4 * p 0 - (5 * Wc + 3 * (√5 * Wc)) / 4 * p 1)) + Wc * ((2 * Wc + √5 * Wc) / 2 - p 0)
          + (25*√5*Wc/4 - 7*√5/4 + 55*Wc/4 - 17/4) := by
        simp only [cc, ss, lam, Kc, Pc, S5]
        linear_combination (-3*p 1*√5^2/40 - 7*p 1*√5/20 - 3*p 1/8 - √5^2/40 - 7*√5/40 - 1/4) * hW + (p 0*Wc/8 + 3*p 1*√5/20 + 13*p 1/40 + √5/20 + 15*Wc/16 - 7/80) * h5
      have a := mul_nonneg hq0 (sub_nonneg.2 f4)
      have b := mul_nonneg hw0 (sub_nonneg.2 f0)
      have c : (0 : ℝ) ≤ 25*√5*Wc/4 - 7*√5/4 + 55*Wc/4 - 17/4 := by linarith
      linarith
    · have e : S5 / 2 - (-ss * p 0 + cc * p 1 + Kc / 2 * ss + lam * cc) = Wc * ((2 * Wc + √5 * Wc) / 2 - ((√5 - 1) / 4 * p 0 + (5 * Wc + 3 * (√5 * Wc)) / 4 * p 1)) + (√5 * Wc / 2 + 3 * Wc / 2) * ((2 * Wc + √5 * Wc) / 2 - (-(1 + √5) / 4 * p 0 + (5 * Wc + √5 * Wc) / 4 * p 1)) := by
        simp only [cc, ss, lam, Kc, Pc, S5]
        linear_combination (p 1*√5^2/40 + 7*p 1*√5/20 + 5*p 1/8 - 3*√5^2/40 - 21*√5/40 - 3/4) * hW + (-p 0*Wc/8 - p 1*√5/20 - 23*p 1/40 + 3*√5/20 - 15*Wc/16 + 79/80) * h5
      have a := mul_nonneg hw0 (sub_nonneg.2 f1)
      have b := mul_nonneg hq0 (sub_nonneg.2 f2)
      linarith
  · change |(mv A5 p + Tr5) 2| ≤ S5 / 2
    rw [c5_2]
    have : (2 : ℝ) ≤ S5 := by
      simp only [S5, Pc]
      linarith
    linarith

theorem plane5 {p : E3} (hp : p ∈ prism 5 (3 / 2)) : dot n5 (mv A5 p + Tr5) ≤ 0 := by
  have h5 := P5.h5
  have hW := P5.hW
  obtain ⟨f0, -⟩ := faces hp
  have e : dot n5 (mv A5 p + Tr5) = p 0 - (2 * Wc + √5 * Wc) / 2 := by
    rw [show dot n5 (mv A5 p + Tr5) = cc * (mv A5 p + Tr5) 0 + -ss * (mv A5 p + Tr5) 1 from ?_,
      c5_0, c5_1]
    · simp only [cc, ss, lam, Kc, Pc, S5]
      linear_combination (p 0*√5^2/80 + p 0*√5/8 + 5*p 0/16 - √5^3*Wc/160 - 3*√5^2*Wc/40 - 9*√5*Wc/32 - 5*Wc/16) * hW + (-p 0*√5/40 - p 0/8 + √5^2*Wc/80 + 7*√5*Wc/80 + Wc/8) * h5
    · simp [dot, n5, Fin.sum_univ_three]
  rw [e]
  linarith

/-- `Rz(π)`。 -/
def Rpi : M3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem Rpi_SO : Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rpi, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  · rw [Matrix.det_fin_three]; simp [Rpi]

/-- 五角柱は `p ↦ −Rz(π) p = (p₀, p₁, −p₂)` で自分に移る。 -/
theorem neg_Rpi_mem {p : E3} (hp : p ∈ prism 5 (3 / 2)) : -mv Rpi p ∈ prism 5 (3 / 2) := by
  obtain ⟨hk, hz⟩ := hp
  have e0 : (-mv Rpi p) 0 = p 0 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  have e1 : (-mv Rpi p) 1 = p 1 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  have e2 : (-mv Rpi p) 2 = -p 2 := by simp [Rpi, mv_apply, Fin.sum_univ_three]
  refine ⟨fun k => ?_, ?_⟩
  · rw [e0, e1]; exact hk k
  · rw [e2, abs_neg]; exact hz

theorem S5_pos : (0 : ℝ) < S5 := by
  obtain ⟨r1, r2, w1, w2, q1, q2⟩ := P5.bnd
  simp only [S5]
  linarith

/-- **pr5l15incub_n02 の上界。** 五角柱（辺 1・高さ 3/2）2 個は辺 `s*` の立方体に入る（回転と並進だけ）。 -/
theorem pr5l15_fits : Fits (prism 5 (3 / 2)) cube 2 S5 := by
  have hs : (0 : ℝ) < S5 := S5_pos
  have hA2 : A5 * Rpi ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mul_mem A5_SO Rpi_SO
  let g1 : Motion := UpperG.place A5 (UpperG.orth_of_SO A5_SO) Tr5
  let g2 : Motion := UpperG.place (A5 * Rpi) (UpperG.orth_of_SO hA2) (-Tr5)
  have hg1 : ∀ p, g1 p = mv A5 p + Tr5 := fun p => UpperG.place_apply _ _ _ _
  have hg2 : ∀ p, g2 p = -(mv A5 (-mv Rpi p) + Tr5) := fun p => by
    rw [UpperG.place_apply, mv_mul, mv_neg', neg_add, neg_neg]
  refine ⟨![g1, g2], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper A5_SO _
    · exact UpperG.place_proper hA2 _
  · fin_cases i
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g1 p) j| ≤ S5 / 2
      rw [hg1]
      exact bound5 hp j
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g2 p) j| ≤ S5 / 2
      rw [hg2, PiLp.neg_apply, abs_neg]
      exact bound5 (neg_Rpi_mem hp) j
  · have hlo : ∀ q ∈ g1 '' prism 5 (3 / 2), dot n5 q ≤ 0 := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg1]
      exact plane5 hp
    have hhi : ∀ q ∈ g2 '' prism 5 (3 / 2), 0 ≤ dot n5 q := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg2, UpperG.dot_neg_right]
      have := plane5 (neg_Rpi_mem hp)
      linarith
    have hd := UpperG.disjoint_of_plane n5_ne _ _ hlo hhi
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L.Pr5l15Upper
