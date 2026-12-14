import PackLean.NS5L.ApWidth
import PackLean.NS5L.TreeTSound

/-!
# NS5L：幅の型の反角柱で、帯の外を箱の木（葉 D・T・W だけ）で埋めるときのつなぎ（2026-12-07、課題 NS5Lap）

ap8 は帯の補題（`ApW.ap_width`）が `|S| ≤ 14/25` までしか言えず、これは `1/√3` より小さい。残り（駒の軸が
立方体の対角から数度の内）は `TreeT` の木で埋める：葉 T が帯（幅の補題が受け持つ）、葉 W が頂点の組の幅。
面の葉 F は使わない（`cfg.h = 0`）。

* `row_le`：入る置き方では、頂点の組の行 `i` の差は `s` 以下。
* `band_hT`：葉 T の表 `[[[0, 0, bd, −bn], [0, 0, −bd, −bn]]]`（`|R i 2| < bn/bd`）の置き方は入らない。
* `no_proper_of_side0`：`side0_of_treeT` の結論（面 0 の式 `(g⁻¹ 0)₀ < ρ`）を `ρ = 0` で使い、駒の対称
  `Rz(π)`（`m` が偶数）で符号を返して矛盾にする。木に F の葉がないので `ρ` は何でもよい。
* `no_proper_of_treeT`：木が受理なら、回転の置き方では駒は 1 個も入らない。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Pointwise Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace ApW

/-- 入る置き方では、頂点の組 `n`・`k` の行 `i` の差は `s` 以下。 -/
theorem row_le {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs0 : 0 ≤ s) {g : Motion}
    (hin : g '' antiprism m ⊆ s • cube) (i : Fin 3) (n k : ℕ) :
    rotMat g i 0 * (apVert m n 0 - apVert m k 0) + rotMat g i 1 * (apVert m n 1 - apVert m k 1)
      + rotMat g i 2 * (apVert m n 2 - apVert m k 2) ≤ s := by
  have ap := abs_le_of_mem_smul_cube hs0 (hin ⟨apVert m n, apVert_mem hm n, rfl⟩) i
  have aq := abs_le_of_mem_smul_cube hs0 (hin ⟨apVert m k, apVert_mem hm k, rfl⟩) i
  rw [motion_apply_coord, Fin.sum_univ_three] at ap aq
  rw [abs_le] at ap aq
  linarith [ap.2, aq.1]

/-- **葉 T（帯）。** 幅の補題が `|S| ≤ bn/bd` で言えれば、`|R i 2| < bn/bd` の置き方は入らない。 -/
theorem band_hT {m : ℕ} (hm : 3 ≤ m) {w s : ℝ} (hs0 : 0 ≤ s) (hs : s < w) {bn bd : ℤ}
    (hbd : 0 < bd)
    (hw : ∀ x y S : ℝ, x ^ 2 + y ^ 2 + S ^ 2 = 1 → |S| ≤ (bn : ℝ) / bd → ∃ n k : ℕ,
      w ≤ x * (apVert m n 0 - apVert m k 0) + y * (apVert m n 1 - apVert m k 1)
        + S * (apVert m n 2 - apVert m k 2))
    {lins : List (List (List ℤ))} (hl : lins = [[[0, 0, bd, -bn], [0, 0, -bd, -bn]]]) :
    ∀ (k : ℕ) (g : Motion) (i : Fin 3), g '' antiprism m ⊆ s • cube → lins.getD k [] ≠ [] →
      (∀ row ∈ lins.getD k [], RowGt g i row) → False := by
  intro k g i hin hne hrows
  subst hl
  have hbd' : (0 : ℝ) < bd := by exact_mod_cast hbd
  rcases k with _ | k
  · have h1 := hrows [0, 0, bd, -bn] (by simp)
    have h2 := hrows [0, 0, -bd, -bn] (by simp)
    simp only [RowGt, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
    push_cast at h1 h2
    have hS : |rotMat g i 2| ≤ (bn : ℝ) / bd := by
      rw [abs_le]
      exact ⟨neg_le.2 ((le_div_iff₀ hbd').2 (by linarith)), (le_div_iff₀ hbd').2 (by linarith)⟩
    obtain ⟨n, k', hnk⟩ := hw _ _ _ (rotMat_row_sq g i) hS
    have := row_le hm hs0 hin i n k'
    linarith
  · exact hne (by simp)

/-! ## 駒の対称 `Rz(π)` -/

/-- z 軸のまわりの半回転。 -/
def rotPi : M3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

set_option linter.flexible false in
theorem rotPi_sq : rotPi * rotPi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPi, Matrix.mul_apply, Fin.sum_univ_three]

set_option linter.flexible false in
theorem rotPi_T : rotPiᵀ = rotPi := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPi, Matrix.transpose_apply]

set_option linter.flexible false in
theorem rotPi_SO : rotPi ∈ SO3 := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 (by rw [rotPi_T, rotPi_sq]), ?_⟩
  rw [Matrix.det_fin_three]
  simp [rotPi]

set_option linter.flexible false in
theorem mv_rotPi (p : E3) :
    (mv rotPi p) 0 = -p 0 ∧ (mv rotPi p) 1 = -p 1 ∧ (mv rotPi p) 2 = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rotPi, Fin.sum_univ_three]

/-- `m` が偶数なら、半回転は反角柱を自分に移す（面 `n` は面 `n + m` へ）。 -/
theorem rotPi_mem {m : ℕ} (hm : 0 < m) (hev : Even m) {p : E3} (hp : p ∈ antiprism m) :
    mv rotPi p ∈ antiprism m := by
  rw [mem_antiprism_iff hm] at hp ⊢
  obtain ⟨h2, hk⟩ := hp
  obtain ⟨e0, e1, e2⟩ := mv_rotPi p
  refine ⟨by rw [e2]; exact h2, fun n => ?_⟩
  have h := hk (n + m)
  have e : apF m (n + m) p = apF m n (mv rotPi p) := by
    unfold apF
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hang : π * ((n + m : ℕ) : ℝ) / m = π * n / m + π := by push_cast; field_simp
    have hsg : (-1 : ℝ) ^ (n + m + 1) = (-1) ^ (n + 1) := by
      rw [show n + m + 1 = (n + 1) + m by ring, pow_add, hev.neg_one_pow, mul_one]
    rw [hang, cos_add_pi, sin_add_pi, hsg, e0, e1, e2]
    ring
  rw [← e]
  exact h

/-- 回転の置き方の全部で `(g⁻¹ 0)₀ < 0` なら、回転の置き方では入らない（`g` と `g ∘ Rz(π)` に使う）。 -/
theorem no_proper_of_side0 {m : ℕ} (hm : 0 < m) (hev : Even m) {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' antiprism m ⊆ s • cube → g.symm 0 0 < 0) :
    ∀ g : Motion, IsProper g → ¬ g '' antiprism m ⊆ s • cube := by
  intro g hg hin
  have hA : rotMat g * rotPi ∈ SO3 := mul_mem (PolyLP.rotMat_mem_SO hg) rotPi_SO
  let g' : Motion := UpperG.place (rotMat g * rotPi) (UpperG.orth_of_SO hA) (g 0)
  have hx : ∀ x, g' x = g (mv rotPi x) := fun x => by
    rw [UpperG.place_apply, PolyLP.motion_eq_mv g (mv rotPi x), mv_mul]
  have hin' : g' '' antiprism m ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hx]
    exact hin ⟨_, rotPi_mem hm hev hp, rfl⟩
  have hsy : g'.symm 0 = mv rotPi (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq, hx, ← mv_mul, rotPi_sq, mv_one,
      AffineIsometryEquiv.apply_symm_apply]
  have h1 := h0 g hg hin
  have h2 := h0 g' (UpperG.place_proper hA _) hin'
  rw [hsy, (mv_rotPi _).1] at h2
  linarith

/-- **木から「入らない」へ。** 葉が D・T・W だけの木（`cfg.h = 0`）が受理され、葉 T の置き方が入らないなら、
回転の置き方では反角柱は 1 個も入らない。 -/
theorem no_proper_of_treeT {m : ℕ} (hm : 3 ≤ m) (hev : Even m) {s : ℝ} (hs0 : 0 ≤ s) (cfg : CfgT)
    (toks : List TokT) (hrun : runOkT cfg toks = true) (hden : 0 < cfg.base.den)
    (hD : 0 < cfg.base.D) (hc : (cfg.base.D : ℝ) * s / 2 ≤ cfg.base.c) (hh0 : cfg.base.h = 0)
    (hpts : ∀ k, ∃ x ∈ antiprism m, ∀ j, (cfg.base.D : ℝ) * x j = ptOf cfg.base.pts k j)
    (hsyms : ∀ k, symM (cfg.base.syms.getD k idL) ∈ Gc)
    (hT : ∀ (k : ℕ) (g : Motion) (i : Fin 3), g '' antiprism m ⊆ s • cube →
      cfg.lins.getD k [] ≠ [] → (∀ row ∈ cfg.lins.getD k [], RowGt g i row) → False) :
    ∀ g : Motion, IsProper g → ¬ g '' antiprism m ⊆ s • cube :=
  no_proper_of_side0 (by omega) hev
    (side0_of_treeT hs0 cfg toks hrun hden hD hc (by rw [hh0]; simp) hpts hsyms hT)

end ApW

end

end PackLean.NS5L
