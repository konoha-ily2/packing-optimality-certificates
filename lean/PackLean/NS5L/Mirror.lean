import PackLean.NS5L.Orbit
import PackLean.Formal.Refl

/-!
# NS5L 段 1：鏡映込みの置き方を回転の置き方へ（面 0 の仮定、2026-12-02）

設計 `plan/NS5L_design.md` 8 節の 3 つ目（鏡映 `R ↦ −R`）の代わり。角柱は鏡映
`ψ : (y₀, y₁, y₂) ↦ (y₀, −y₁, y₂)` で自分に移り（側面 `j` は `−j mod m` へ）、`ψ` は面 0 の値 `y₀` を
変えない。鏡映込みの置き方 `g`（行列式 −1）は `g ∘ ψ` が回転の置き方になり、置いた集合は `g(K)` に
含まれ、`(g ∘ ψ)⁻¹ 0` の座標 0 は `g⁻¹ 0` の座標 0 と同じ。したがって面 0 の仮定は回転の置き方
（`IsProper`）だけで足りる。箱の木は SO(3) だけ覆えばよい（`R ↦ −R` の議論は要らない）。

角柱は中心について対称とは限らない（五角柱は対称でない）ので、`y ↦ −y` ではなく `ψ` を使う。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Matrix Pointwise

noncomputable section

/-- 鏡映 `(y₀, y₁, y₂) ↦ (y₀, −y₁, y₂)` の行列。 -/
def flipY : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem flipY_orth : flipYᵀ * flipY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipY, Matrix.mul_apply, Fin.sum_univ_three]

/-- 鏡映 `ψ` の線形の等長写像。 -/
def flipLI : E3 ≃ₗᵢ[ℝ] E3 := PackLean.Formal.UpperG.rotLI flipY flipY_orth

theorem flipLI_apply (y : E3) : flipLI y = mv flipY y := rfl

theorem flipLI_symm_apply (y : E3) : flipLI.symm y = mv flipYᵀ y := rfl

/-- `ψ` の行列式は −1。 -/
theorem det_flipLI : LinearMap.det (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
  rw [← LinearMap.det_toMatrix stdB.toBasis]
  have h : LinearMap.toMatrix stdB.toBasis stdB.toBasis (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3)
      = flipY := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, flipLI_apply, mv_apply]
    fin_cases i <;> fin_cases j <;> simp [flipY, Fin.sum_univ_three]
  rw [h]
  simp [flipY, Matrix.det_fin_three]

/-- `ψ` は角柱を自分に移す（側面 `j` の値は、映した点では面 `(m − j) mod m` の値）。 -/
theorem flip_mem_prism {m : ℕ} (hm : 3 ≤ m) {L : ℝ} {y : E3} (hy : y ∈ prism m L) :
    flipLI y ∈ prism m L := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact this.ne'
  rw [flipLI_apply]
  refine ⟨fun j => ?_, ?_⟩
  · have hjN : (j : ℕ) ≤ m := j.isLt.le
    set N := m - (j : ℕ) with hN
    have hNc : (N : ℝ) = m - (j : ℕ) := by
      rw [hN, Nat.cast_sub hjN]
    set q := N / m with hq
    have hdm : ((N % m : ℕ) : ℝ) + m * (q : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N m
    let j' : Fin m := ⟨N % m, Nat.mod_lt _ (by omega)⟩
    have hj' : ((j' : ℕ) : ℝ) = ((N % m : ℕ) : ℝ) := rfl
    have hang : 2 * π * ((j' : ℕ) : ℝ) / m
        = -(2 * π * (j : ℕ) / m) + (((1 : ℤ) - (q : ℤ) : ℤ) : ℝ) * (2 * π) := by
      rw [hj', show ((N % m : ℕ) : ℝ) = N - m * (q : ℝ) by linarith, hNc]
      simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast]
      field_simp
      ring
    have hc : cos (2 * π * ((j' : ℕ) : ℝ) / m) = cos (2 * π * (j : ℕ) / m) := by
      rw [hang, cos_add_int_mul_two_pi, cos_neg]
    have hs : sin (2 * π * ((j' : ℕ) : ℝ) / m) = -sin (2 * π * (j : ℕ) / m) := by
      rw [hang, sin_add_int_mul_two_pi, sin_neg]
    have h := hy.1 j'
    rw [hc, hs] at h
    simp [flipY, Fin.sum_univ_three]
    linarith
  · simpa [flipY, Fin.sum_univ_three] using hy.2

/-- **鏡映込みから回転へ。** 回転の置き方（`IsProper`）で面 0 が中心を内側に置けば、
鏡映込みのどの置き方でも同じ。 -/
theorem side0_of_proper {m : ℕ} (hm : 3 ≤ m) {L s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' prism m L ⊆ s • cube → g.symm 0 0 < inr m) :
    ∀ g : Motion, g '' prism m L ⊆ s • cube → g.symm 0 0 < inr m := by
  intro g hin
  rcases det_motion g with hd | hd
  · exact h0 g hd hin
  · let g' : Motion := flipLI.toAffineIsometryEquiv.trans g
    have hp : IsProper g' := by
      have hlin : (g'.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
          = (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ
            (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
        refine LinearMap.ext fun x => ?_
        rfl
      rw [IsProper, hlin, LinearMap.det_comp, hd, det_flipLI]
      norm_num
    have hin' : g' '' prism m L ⊆ s • cube := by
      rintro _ ⟨y, hy, rfl⟩
      exact hin ⟨flipLI y, flip_mem_prism hm hy, rfl⟩
    have hsymm : g'.symm 0 = flipLI.symm (g.symm 0) := by
      rw [AffineIsometryEquiv.symm_apply_eq]
      change (0 : E3) = g (flipLI (flipLI.symm (g.symm 0)))
      rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
    have h := h0 g' hp hin'
    rw [hsymm, flipLI_symm_apply] at h
    simpa [flipY, Fin.sum_univ_three, Matrix.transpose_apply] using h

/-- pr5 の下界（鏡映込み）を「回転の置き方で面 0 が中心を内側に置く」の 1 つの仮定まで減らしたもの。 -/
theorem pr5_not_fitsRefl_of_proper_side0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2)
    (h0 : ∀ g : Motion, IsProper g → g '' prism 5 1 ⊆ s • cube → g.symm 0 0 < inr 5) :
    ¬ FitsRefl (prism 5 1) cube 2 s :=
  pr5_not_fitsRefl_of_side0 hs0 hs (side0_of_proper (by norm_num) h0)

end

end PackLean.NS5L
