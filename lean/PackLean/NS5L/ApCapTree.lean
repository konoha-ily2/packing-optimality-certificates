import PackLean.NS5L.ApBandTree

/-!
# NS5L：反角柱のふたの面を箱の木（`TreeT`）で示すときのつなぎ（2026-12-07、課題 NS5La12）

設計 `plan/NS5L_design.md` 31.4・35 節。ap12 は `s* = 2 R cos(π/24) > 2h` なので、ふたの補題
（`Anti.cap_face_disc`、`s < 2h` のとき）が使えず、角柱の件と同じく「駒を y 軸のまわりに 1/4 回した」木でふたを示す。
どれも `m` について一般。

* `cq`・`capKa`：ふたの法線を x 軸に向けた反角柱 `{p | cq p ∈ antiprism m}`（`Pr3Lower.capQ` と同じ行列。
  重い木を読まないようにここに置く）。
* `cap_frame`：`capKa` の回転の置き方で `(g⁻¹ 0)₀ < h/2` なら、反角柱の回転の置き方で上のふたが中心を内側に置く。
* `cap_all`：鏡映（`flipY`）と、軸のまわりに `π/m` 回して上下を返す対称（`arot (π/m) (−1)`）で、
  どの置き方でも `|(g⁻¹ 0)₂| < h/2`。
* `band_hT_cap`：葉 T の表 `[[[bd, 0, 0, −bn], [−bd, 0, 0, −bn]]]`（`|R' i 0| < bn/bd`、駒の軸は木の座標で `e₀`）の
  置き方は入らない（幅の補題 `hw` を向き `(−R' i 2, R' i 1, R' i 0)` に使う）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Pointwise Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace ApCap

/-- y 軸のまわりの 1/4 回転（`e₀ ↦ e₂`）。 -/
def cq : M3 := !![0, 0, -1; 0, 1, 0; 1, 0, 0]

set_option linter.flexible false in
theorem cq_orth : cqᵀ * cq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cq, Matrix.mul_apply, Fin.sum_univ_three]

set_option linter.flexible false in
theorem cq_orth' : cq * cqᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cq, Matrix.mul_apply, Fin.sum_univ_three]

set_option linter.flexible false in
theorem cq_SO : cq ∈ SO3 := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 cq_orth, ?_⟩
  rw [Matrix.det_fin_three]
  simp [cq]

/-- ふたの法線を x 軸に向けた反角柱。 -/
def capKa (m : ℕ) : Set E3 := {p | mv cq p ∈ antiprism m}

theorem cqt_0 (y : E3) : (mv cqᵀ y) 0 = y 2 := by
  simp [cq, Fin.sum_univ_three, Matrix.transpose_apply]

theorem cqt_1 (y : E3) : (mv cqᵀ y) 1 = y 1 := by
  simp [cq, Fin.sum_univ_three, Matrix.transpose_apply]

theorem cqt_2 (y : E3) : (mv cqᵀ y) 2 = -y 0 := by
  simp [cq, Fin.sum_univ_three, Matrix.transpose_apply]

theorem cqt_mem {m : ℕ} {y : E3} (hy : y ∈ antiprism m) : mv cqᵀ y ∈ capKa m := by
  show mv cq (mv cqᵀ y) ∈ antiprism m
  rw [← mv_mul, cq_orth', mv_one]
  exact hy

/-- **枠の回転。** `capKa` の回転の置き方で `(g⁻¹ 0)₀ < h/2` なら、反角柱の回転の置き方で上のふたが中心を内側に置く。 -/
theorem cap_frame {m : ℕ} {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' capKa m ⊆ s • cube → g.symm 0 0 < antiH m / 2) :
    ∀ g : Motion, IsProper g → g '' antiprism m ⊆ s • cube → g.symm 0 2 < antiH m / 2 := by
  intro g hg hin
  have hA : rotMat g * cq ∈ SO3 := mul_mem (PolyLP.rotMat_mem_SO hg) cq_SO
  let g' : Motion := UpperG.place (rotMat g * cq) (UpperG.orth_of_SO hA) (g 0)
  have hx : ∀ x, g' x = g (mv cq x) := fun x => by
    rw [UpperG.place_apply, PolyLP.motion_eq_mv g (mv cq x), mv_mul]
  have hin' : g' '' capKa m ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hx]
    exact hin ⟨_, hp, rfl⟩
  have hsy : g'.symm 0 = mv cqᵀ (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq, hx, ← mv_mul, cq_orth', mv_one,
      AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' (UpperG.place_proper hA _) hin'
  rw [hsy, cqt_0] at h
  exact h

/-- **両方のふた（鏡映込み）。** 回転の置き方で上のふたが中心を内側に置けば、どの置き方でも `|(g⁻¹ 0)₂| < h/2`。 -/
theorem cap_all {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hP : ∀ g : Motion, IsProper g → g '' antiprism m ⊆ s • cube → g.symm 0 2 < antiH m / 2) :
    ∀ g : Motion, g '' antiprism m ⊆ s • cube → |g.symm 0 2| < antiH m / 2 := by
  have up : ∀ g : Motion, g '' antiprism m ⊆ s • cube → g.symm 0 2 < antiH m / 2 := by
    intro g hin
    rcases det_motion g with hd | hd
    · exact hP g hd hin
    · let g' : Motion := flipLI.toAffineIsometryEquiv.trans g
      have hp : IsProper g' := by
        have hlin : (g'.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
            = (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ
              (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
          refine LinearMap.ext fun x => ?_
          rfl
        rw [IsProper, hlin, LinearMap.det_comp, hd, det_flipLI]
        norm_num
      have hin' : g' '' antiprism m ⊆ s • cube := by
        rintro _ ⟨y, hy, rfl⟩
        exact hin ⟨flipLI y, flip_mem_antiprism hm hy, rfl⟩
      have hsymm : g'.symm 0 = flipLI.symm (g.symm 0) := by
        rw [AffineIsometryEquiv.symm_apply_eq]
        change (0 : E3) = g (flipLI (flipLI.symm (g.symm 0)))
        rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
      have h := hP g' hp hin'
      rw [hsymm, flipLI_symm_apply] at h
      simpa [flipY, Fin.sum_univ_three, Matrix.transpose_apply] using h
  intro g hin
  rw [abs_lt]
  refine ⟨?_, up g hin⟩
  have hA : (arot (π * ((1 : ℕ) : ℝ) / m) ((-1) ^ 1))ᵀ * arot (π * ((1 : ℕ) : ℝ) / m) ((-1) ^ 1) = 1 :=
    arot_orth _ _ (neg_one_pow_sq 1)
  let r := UpperG.rotLI (arot (π * ((1 : ℕ) : ℝ) / m) ((-1) ^ 1)) hA
  let g' : Motion := r.toAffineIsometryEquiv.trans g
  have hin' : g' '' antiprism m ⊆ s • cube := by
    rintro _ ⟨y, hy, rfl⟩
    exact hin ⟨r y, arot_mem hm 1 hy, rfl⟩
  have hsymm : g'.symm 0 = r.symm (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq]
    change (0 : E3) = g (r (r.symm (g.symm 0)))
    rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
  have h := up g' hin'
  rw [hsymm] at h
  have e1 : r (r.symm (g.symm 0)) = g.symm 0 := r.apply_symm_apply _
  have e3 : (r (r.symm (g.symm 0))) 2 = (-1) ^ 1 * (r.symm (g.symm 0)) 2 :=
    (mv_arot (π * ((1 : ℕ) : ℝ) / m) ((-1) ^ 1) (r.symm (g.symm 0))).2.2
  rw [e1, pow_one] at e3
  linarith

/-- **葉 T（帯、ふたの木の座標）。** 幅の補題が `|S| ≤ bn/bd` で言えれば、`|R' i 0| < bn/bd` の置き方は入らない。 -/
theorem band_hT_cap {m : ℕ} (hm : 3 ≤ m) {w s : ℝ} (hs0 : 0 ≤ s) (hs : s < w) {bn bd : ℤ}
    (hbd : 0 < bd)
    (hw : ∀ x y S : ℝ, x ^ 2 + y ^ 2 + S ^ 2 = 1 → |S| ≤ (bn : ℝ) / bd → ∃ n k : ℕ,
      w ≤ x * (apVert m n 0 - apVert m k 0) + y * (apVert m n 1 - apVert m k 1)
        + S * (apVert m n 2 - apVert m k 2))
    {lins : List (List (List ℤ))} (hl : lins = [[[bd, 0, 0, -bn], [-bd, 0, 0, -bn]]]) :
    ∀ (k : ℕ) (g : Motion) (i : Fin 3), g '' capKa m ⊆ s • cube → lins.getD k [] ≠ [] →
      (∀ row ∈ lins.getD k [], RowGt g i row) → False := by
  intro k g i hin hne hrows
  subst hl
  have hbd' : (0 : ℝ) < bd := by exact_mod_cast hbd
  rcases k with _ | k
  · have h1 := hrows [bd, 0, 0, -bn] (by simp)
    have h2 := hrows [-bd, 0, 0, -bn] (by simp)
    simp only [RowGt, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
    push_cast at h1 h2
    have hS : |rotMat g i 0| ≤ (bn : ℝ) / bd := by
      rw [abs_le]
      exact ⟨neg_le.2 ((le_div_iff₀ hbd').2 (by linarith)), (le_div_iff₀ hbd').2 (by linarith)⟩
    have hrow := rotMat_row_sq g i
    obtain ⟨n, k', hnk⟩ := hw (-rotMat g i 2) (rotMat g i 1) (rotMat g i 0)
      (by rw [neg_sq]; linarith) hS
    have ap := abs_le_of_mem_smul_cube hs0 (hin ⟨_, cqt_mem (apVert_mem hm n), rfl⟩) i
    have aq := abs_le_of_mem_smul_cube hs0 (hin ⟨_, cqt_mem (apVert_mem hm k'), rfl⟩) i
    rw [motion_apply_coord, Fin.sum_univ_three, cqt_0, cqt_1, cqt_2] at ap aq
    rw [abs_le] at ap aq
    linarith [ap.2, aq.1]
  · exact hne (by simp)

end ApCap

end

end PackLean.NS5L
