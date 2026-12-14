import PackLean.NS5L.Centre
import PackLean.Formal.UpperG

/-!
# NS5L 段 1：側面の軌道（側面 k を代表 0 へ、駒の回転で。2026-12-02）

設計 `plan/NS5L_design.md` 2 節 3。角柱 `prism m L` は z 軸のまわりの角 `2πk/m` の回転 `r` で自分に
移る（`zrot_image_prism`）。入る置き方 `g` について `g' = g ∘ r` も入り（置いた集合は `g(K)` に含まれる）、
`g'⁻¹ 0 = r⁻¹ (g⁻¹ 0)` の面 0 の値は `g⁻¹ 0` の面 `k` の値に等しい。したがって
「入るどの置き方でも面 0 が中心を内側に置く」から「入るどの置き方でも全部の側面が中心を内側に置く」。

* `zrot α`：z 軸のまわりの角 `α` の回転の行列、`zrotLI α`：その線形の等長写像（`Formal.UpperG.rotLI`）。
* `zrot_mem_prism`：`y ∈ prism m L` なら角 `2πk/m` で回した点も `prism m L` に入る。
* `side_of_side0`：面 0 の仮定から全部の側面の仮定へ。
* `prism_not_fitsRefl_two_of_side0`・`pr5_not_fitsRefl_of_side0`：`Centre` の組み立てを面 0 の仮定 1 つで。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Matrix Pointwise

noncomputable section

/-- z 軸のまわりの角 `α` の回転の行列。 -/
def zrot (α : ℝ) : M3 := !![cos α, -sin α, 0; sin α, cos α, 0; 0, 0, 1]

theorem zrot_orth (α : ℝ) : (zrot α)ᵀ * zrot α = 1 := by
  have h := sin_sq_add_cos_sq α
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zrot, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

/-- 回転 `zrot α` の線形の等長写像。 -/
def zrotLI (α : ℝ) : E3 ≃ₗᵢ[ℝ] E3 := PackLean.Formal.UpperG.rotLI (zrot α) (zrot_orth α)

theorem zrotLI_apply (α : ℝ) (y : E3) : zrotLI α y = mv (zrot α) y := rfl

theorem zrotLI_symm_apply (α : ℝ) (y : E3) : (zrotLI α).symm y = mv (zrot α)ᵀ y := rfl

/-- 角 `2πk/m` の回転は角柱の側面を番号 `k` だけずらす：面 `j` の値は、回した点では
面 `(j − k) mod m` の値。 -/
theorem zrot_mem_prism {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (k : Fin m) {y : E3} (hy : y ∈ prism m L) :
    zrotLI (2 * π * (k : ℕ) / m) y ∈ prism m L := by
  set α := 2 * π * (k : ℕ) / m with hα
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact this.ne'
  rw [zrotLI_apply]
  refine ⟨fun j => ?_, ?_⟩
  · -- 面 j の値は y の面 j' = (j + m − k) mod m の値
    have hkN : (k : ℕ) ≤ (j : ℕ) + m := by have := k.isLt; omega
    set N := (j : ℕ) + m - (k : ℕ) with hN
    have hNc : (N : ℝ) = (j : ℕ) + m - (k : ℕ) := by
      rw [hN, Nat.cast_sub hkN]; push_cast; ring
    set q := N / m with hq
    have hdm : ((N % m : ℕ) : ℝ) + m * (q : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N m
    let j' : Fin m := ⟨N % m, Nat.mod_lt _ (by omega)⟩
    have hj' : ((j' : ℕ) : ℝ) = ((N % m : ℕ) : ℝ) := rfl
    have hang : 2 * π * ((j' : ℕ) : ℝ) / m
        = (2 * π * (j : ℕ) / m - α) + (((1 : ℤ) - (q : ℤ) : ℤ) : ℝ) * (2 * π) := by
      rw [hj', show ((N % m : ℕ) : ℝ) = N - m * (q : ℝ) by linarith, hNc, hα]
      simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast]
      field_simp
      ring
    have hc : cos (2 * π * ((j' : ℕ) : ℝ) / m) = cos (2 * π * (j : ℕ) / m - α) := by
      rw [hang, cos_add_int_mul_two_pi]
    have hs : sin (2 * π * ((j' : ℕ) : ℝ) / m) = sin (2 * π * (j : ℕ) / m - α) := by
      rw [hang, sin_add_int_mul_two_pi]
    have h := hy.1 j'
    rw [hc, hs, cos_sub, sin_sub] at h
    simp [zrot, Fin.sum_univ_three]
    linarith
  · have h := hy.2
    simpa [zrot, Fin.sum_univ_three] using h

/-- **側面の軌道。** 入るどの置き方でも面 0 が中心を内側に置けば（`(g⁻¹ 0)₀ < ρ`）、
入るどの置き方でも全部の側面が中心を内側に置く。 -/
theorem side_of_side0 {m : ℕ} (hm : 3 ≤ m) {L s : ℝ}
    (h0 : ∀ g : Motion, g '' prism m L ⊆ s • cube → g.symm 0 0 < inr m) :
    ∀ g : Motion, g '' prism m L ⊆ s • cube → ∀ k : Fin m,
      cos (2 * π * (k : ℕ) / m) * g.symm 0 0 + sin (2 * π * (k : ℕ) / m) * g.symm 0 1 < inr m := by
  intro g hin k
  set α := 2 * π * (k : ℕ) / m with hα
  let r := zrotLI α
  let g' : Motion := r.toAffineIsometryEquiv.trans g
  have hin' : g' '' prism m L ⊆ s • cube := by
    rintro _ ⟨y, hy, rfl⟩
    exact hin ⟨r y, zrot_mem_prism hm k hy, rfl⟩
  have hsymm : g'.symm 0 = r.symm (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq]
    change (0 : E3) = g (r (r.symm (g.symm 0)))
    rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' hin'
  rw [hsymm, zrotLI_symm_apply] at h
  simp [zrot, Fin.sum_univ_three, Matrix.transpose_apply] at h
  linarith

/-- `Centre.prism_not_fitsRefl_two_of_side` を面 0 の仮定 1 つで。 -/
theorem prism_not_fitsRefl_two_of_side0 {m : ℕ} (hm : 3 ≤ m) {L s : ℝ} (hL : 0 < L)
    (hs0 : 0 ≤ s) (hs : s < 2 * L) (hρ : L ≤ 17 / 10 * inr m)
    (h0 : ∀ g : Motion, g '' prism m L ⊆ s • cube → g.symm 0 0 < inr m) :
    ¬ FitsRefl (prism m L) cube 2 s :=
  prism_not_fitsRefl_two_of_side hm hL hs0 hs hρ (side_of_side0 hm h0)

/-- pr5 の下界を面 0 の 1 つの仮定まで減らしたもの（鏡映込み）。 -/
theorem pr5_not_fitsRefl_of_side0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2)
    (h0 : ∀ g : Motion, g '' prism 5 1 ⊆ s • cube → g.symm 0 0 < inr 5) :
    ¬ FitsRefl (prism 5 1) cube 2 s :=
  prism_not_fitsRefl_two_of_side0 (by norm_num) one_pos hs0 (by linarith)
    (by linarith [inr_five_ge]) h0

end

end PackLean.NS5L
