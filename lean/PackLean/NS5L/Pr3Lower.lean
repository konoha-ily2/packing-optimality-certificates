import PackLean.NS5L.Pr3Img
import PackLean.NS5L.Pr3l3Side.Run
import PackLean.NS5L.Pr3l3Cap.Run
import PackLean.NS5L.TypeM
import PackLean.NS5L.Orbit
import PackLean.NS5L.TreeGen

/-!
# NS5L 段 5：pr3l3incub_n02 の下界（三角柱 辺 1・高さ 3 を 2 個、辺 `s < s*` の立方体に入らない、2026-12-05）

設計 `plan/NS5L_design.md` 18 節・22 節。`s* = Ŝ(√3, z*)`（`Pr3Root`、`p3l3Poly` の `[2.67509, 2.67510]` の根）。

* 側面：`TreeWSound.side0_of_treeW` に、側面の木（`Pr3l3Side.run_ok`、区切り 80 本）・点（`pt3Ok`）・立方体の
  回転・近傍の葉の定理（`Pr3Img.pr3_hnear`）を渡す → 回転の置き方で面 0（`pr3_side0_proper`）。
  鏡映込みへ（`Mirror.side0_of_proper`）、全部の側面へ（`Orbit.side_of_side0`）。
* ふた：駒を y 軸のまわりに回した `capK`（ふたの法線が x）の木（`Pr3l3Cap.run_ok`、`TreeGen.side0_of_tree_gen`）
  → 上のふた（`pr3_cap_frame`）、鏡映 `y₁ ↦ −y₁`・`y₂ ↦ −y₂` で鏡映込みの両方のふた（`pr3_cap_all`）。
* 全部の面が中心を狭義の内側に置くので、2 個は内部が交わる（`Centre.not_fitsWith_two_of_centre`）。

**下界だけ**。主張 `SpecPr3.pr3l3incub_n02`（`IsMinEdge`）には上界（`s*` で入る配置）が要る（別の課題）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core PackLean.NS5L.Pr3Root
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Matrix Pointwise

noncomputable section

/-! ## 1. 側面 -/

set_option maxRecDepth 100000 in
/-- 側面の木の点 6 個はみな駒の中（整数の検査、√3 は 2 乗で比べる）。 -/
theorem pr3s_pts_ok : Pr3l3Side.cfg.base.pts.all (pt3Ok 3 1 Pr3l3Side.cfg.base.D) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr3s_nil_ok : pt3Ok 3 1 Pr3l3Side.cfg.base.D [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 側面の木の立方体の回転 23 個はみな `Gc`。 -/
theorem pr3s_syms_ok : Pr3l3Side.cfg.base.syms.all symOk = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 面の高さ：`6 h ≤ D √3`。 -/
theorem pr3s_h_ok : leS3 (6 * Pr3l3Side.cfg.base.h) Pr3l3Side.cfg.base.D = true := by decide +kernel

theorem pr3s_D : Pr3l3Side.cfg.base.D = 16777216 := rfl
theorem pr3s_c : Pr3l3Side.cfg.base.c = 22440366 := rfl
theorem pr3s_den : Pr3l3Side.cfg.base.den = 1048576 := rfl

/-- **側面 0（回転の置き方）。** -/
theorem pr3_side0_proper {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Sh √3 z) :
    ∀ g : Motion, IsProper g → g '' prism 3 3 ⊆ s • cube → g.symm 0 0 < inr 3 := by
  obtain ⟨-, hsb⟩ := Sh_mem hl hu
  have hD : 0 < Pr3l3Side.cfg.base.D := by rw [pr3s_D]; norm_num
  refine side0_of_treeW hs0 Pr3l3Side.cfg Pr3l3Side.toks Pr3l3Side.run_ok
    (by rw [pr3s_den]; norm_num) hD ?_ ?_ ?_ ?_ (pr3_hnear hl hu hf hs0 hs)
  · rw [pr3s_D, pr3s_c]; push_cast; linarith
  · have := leS3_sound pr3s_h_ok
    rw [inr3]; push_cast at this; linarith
  · intro k
    obtain ⟨x, hx, hxj⟩ := pt3Ok_sound (Lnum := 3) (Lden := 1) (by norm_num) hD
      (all_getD (d := []) pr3s_pts_ok pr3s_nil_ok k)
    have e : ((3 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 3 := by norm_num
    rw [e] at hx
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) pr3s_syms_ok (by decide +kernel) k)

/-! ## 2. ふた -/

/-- 枠の回転：`capK` の点 `(p₀, p₁, p₂)` を角柱の点 `(−p₂, p₁, p₀)` へ。 -/
def capQ : M3 := !![0, 0, -1; 0, 1, 0; 1, 0, 0]

/-- ふたの法線を x 軸に向けた三角柱。 -/
def capK : Set E3 := {p | mv capQ p ∈ prism 3 3}

theorem capQ_orth : capQᵀ * capQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capQ, Matrix.mul_apply, Fin.sum_univ_three]

theorem capQ_orth' : capQ * capQᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capQ, Matrix.mul_apply, Fin.sum_univ_three]

theorem capQ_SO : capQ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 capQ_orth, ?_⟩
  rw [Matrix.det_fin_three]
  simp [capQ]

/-- **枠の回転。** `capK` の回転の置き方で `(g⁻¹ 0)₀ < 3/2` なら、角柱の回転の置き方で上のふたが中心を内側に置く。 -/
theorem pr3_cap_frame {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' capK ⊆ s • cube → g.symm 0 0 < 3 / 2) :
    ∀ g : Motion, IsProper g → g '' prism 3 3 ⊆ s • cube → g.symm 0 2 < 3 / 2 := by
  intro g hg hin
  have hA : rotMat g * capQ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mul_mem (PolyLP.rotMat_mem_SO hg) capQ_SO
  let g' : Motion := UpperG.place (rotMat g * capQ) (UpperG.orth_of_SO hA) (g 0)
  have hx : ∀ x, g' x = g (mv capQ x) := fun x => by
    rw [UpperG.place_apply, PolyLP.motion_eq_mv g (mv capQ x), mv_mul]
  have hin' : g' '' capK ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hx]
    exact hin ⟨_, hp, rfl⟩
  have hsy : g'.symm 0 = mv capQᵀ (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq, hx, ← mv_mul, capQ_orth', mv_one,
      AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' (UpperG.place_proper hA _) hin'
  rw [hsy] at h
  have e : (mv capQᵀ (g.symm 0)) 0 = g.symm 0 2 := by
    simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
  rwa [e] at h

set_option maxRecDepth 100000 in
/-- ふたの木の点 6 個は、角柱の座標へ戻すとみな駒の中。 -/
theorem pr3c_pts_ok : Pr3l3Cap.cfg.pts.all
    (fun p => pt3Ok 3 1 Pr3l3Cap.cfg.D [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr3c_nil_ok : (fun p : List ℤ => pt3Ok 3 1 Pr3l3Cap.cfg.D [-(p.getD 2 0), p.getD 1 0, p.getD 0 0])
    [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr3c_syms_ok : Pr3l3Cap.cfg.syms.all symOk = true := by decide +kernel

theorem pr3c_D : Pr3l3Cap.cfg.D = 16777216 := rfl
theorem pr3c_c : Pr3l3Cap.cfg.c = 22440366 := rfl
theorem pr3c_h : Pr3l3Cap.cfg.h = 25163824 := rfl
theorem pr3c_den : Pr3l3Cap.cfg.den = 1048576 := rfl

/-- **ふた（`capK` の回転の置き方で面 0）。** -/
theorem pr3_cap0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 267510 / 100000) :
    ∀ g : Motion, IsProper g → g '' capK ⊆ s • cube → g.symm 0 0 < 3 / 2 := by
  have hD : 0 < Pr3l3Cap.cfg.D := by rw [pr3c_D]; norm_num
  refine side0_of_tree_gen hs0 Pr3l3Cap.cfg Pr3l3Cap.toks Pr3l3Cap.run_ok
    (by rw [pr3c_den]; norm_num) hD ?_ ?_ ?_ ?_
  · rw [pr3c_D, pr3c_c]; push_cast; linarith
  · rw [pr3c_D, pr3c_h]; norm_num
  · intro k
    have hk := all_getD (d := []) pr3c_pts_ok pr3c_nil_ok k
    obtain ⟨y, hy, hyj⟩ := pt3Ok_sound (Lnum := 3) (Lden := 1) (by norm_num) hD hk
    have e : ((3 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 3 := by norm_num
    rw [e] at hy
    refine ⟨mv capQᵀ y, ?_, fun j => ?_⟩
    · show mv capQ (mv capQᵀ y) ∈ prism 3 3
      rw [← mv_mul, capQ_orth', mv_one]
      exact hy
    · have h0 := hyj 0
      have h1 := hyj 1
      have h2 := hyj 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
        List.getD_cons_succ] at h0 h1 h2
      push_cast at h0
      have c0 : (mv capQᵀ y) 0 = y 2 := by simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
      have c1 : (mv capQᵀ y) 1 = y 1 := by simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
      have c2 : (mv capQᵀ y) 2 = -y 0 := by simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
      fin_cases j
      · show (Pr3l3Cap.cfg.D : ℝ) * (mv capQᵀ y) 0 = (((Pr3l3Cap.cfg.pts.getD k []).getD 0 0 : ℤ) : ℝ)
        rw [c0]; exact h2
      · show (Pr3l3Cap.cfg.D : ℝ) * (mv capQᵀ y) 1 = (((Pr3l3Cap.cfg.pts.getD k []).getD 1 0 : ℤ) : ℝ)
        rw [c1]; exact h1
      · show (Pr3l3Cap.cfg.D : ℝ) * (mv capQᵀ y) 2 = (((Pr3l3Cap.cfg.pts.getD k []).getD 2 0 : ℤ) : ℝ)
        rw [c2]; linarith
  · intro k
    exact symOk_sound (all_getD (d := idL) pr3c_syms_ok (by decide +kernel) k)

/-- 鏡映 `(y₀, y₁, y₂) ↦ (y₀, y₁, −y₂)`。 -/
def flipZ : M3 := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

theorem flipZ_orth : flipZᵀ * flipZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipZ, Matrix.mul_apply, Fin.sum_univ_three]

def flipZLI : E3 ≃ₗᵢ[ℝ] E3 := PackLean.Formal.UpperG.rotLI flipZ flipZ_orth

theorem flipZLI_apply (y : E3) : flipZLI y = mv flipZ y := rfl

theorem flipZLI_symm_apply (y : E3) : flipZLI.symm y = mv flipZᵀ y := rfl

theorem flipZ_mem_prism {m : ℕ} {L : ℝ} {y : E3} (hy : y ∈ prism m L) : flipZLI y ∈ prism m L := by
  rw [flipZLI_apply]
  have e0 : (mv flipZ y) 0 = y 0 := by simp [flipZ, Fin.sum_univ_three]
  have e1 : (mv flipZ y) 1 = y 1 := by simp [flipZ, Fin.sum_univ_three]
  have e2 : (mv flipZ y) 2 = -y 2 := by simp [flipZ, Fin.sum_univ_three]
  refine ⟨fun k => ?_, ?_⟩
  · rw [e0, e1]; exact hy.1 k
  · rw [e2, abs_neg]; exact hy.2

/-- **両方のふた（鏡映込み）。** 回転の置き方で上のふたが中心を内側に置けば、どの置き方でも `|(g⁻¹ 0)₂| < 3/2`。 -/
theorem pr3_cap_all {s : ℝ}
    (hP : ∀ g : Motion, IsProper g → g '' prism 3 3 ⊆ s • cube → g.symm 0 2 < 3 / 2) :
    ∀ g : Motion, g '' prism 3 3 ⊆ s • cube → |g.symm 0 2| < 3 / 2 := by
  have up : ∀ g : Motion, g '' prism 3 3 ⊆ s • cube → g.symm 0 2 < 3 / 2 := by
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
      have hin' : g' '' prism 3 3 ⊆ s • cube := by
        rintro _ ⟨y, hy, rfl⟩
        exact hin ⟨flipLI y, flip_mem_prism (by norm_num) hy, rfl⟩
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
  let g' : Motion := flipZLI.toAffineIsometryEquiv.trans g
  have hin' : g' '' prism 3 3 ⊆ s • cube := by
    rintro _ ⟨y, hy, rfl⟩
    exact hin ⟨flipZLI y, flipZ_mem_prism hy, rfl⟩
  have hsymm : g'.symm 0 = flipZLI.symm (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq]
    change (0 : E3) = g (flipZLI (flipZLI.symm (g.symm 0)))
    rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
  have h := up g' hin'
  rw [hsymm, flipZLI_symm_apply] at h
  have e : (mv flipZᵀ (g.symm 0)) 2 = -(g.symm 0 2) := by
    simp [flipZ, Fin.sum_univ_three, Matrix.transpose_apply]
  rw [e] at h
  linarith

/-! ## 3. 組み立て -/

/-- **pr3l3incub_n02 の下界（鏡映込み）。** `z` は `f1 √3` の `[zl, zu]` の根、`s* = Ŝ(√3, z)`。
三角柱（辺 1・高さ 3）2 個は、辺 `s < s*` の立方体に入らない。 -/
theorem pr3l3_not_fitsRefl {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Sh √3 z) : ¬ FitsRefl (prism 3 3) cube 2 s := by
  obtain ⟨-, hsb⟩ := Sh_mem hl hu
  have hside := side_of_side0 (m := 3) (L := 3) (by norm_num)
    (side0_of_proper (by norm_num) (pr3_side0_proper hl hu hf hs0 hs))
  have hcap := pr3_cap_all (pr3_cap_frame (pr3_cap0 hs0 (by linarith)))
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  exact mem_interior_prism (hside g hin) (hcap g hin)

theorem pr3l3_not_fits {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Sh √3 z) : ¬ Fits (prism 3 3) cube 2 s :=
  not_fits_of_not_fitsRefl (pr3l3_not_fitsRefl hl hu hf hs0 hs)

/-- **pr3l3incub_n02 の下界。** `p3l3Poly` の `[267509/100000, 267510/100000]` の根 `s*` があって、
三角柱（辺 1・高さ 3）2 個は辺 `s < s*` の立方体に入らない（鏡映込みでも）。 -/
theorem pr3l3_lower : ∃ s' : ℝ, 267509 / 100000 ≤ s' ∧ s' ≤ 267510 / 100000 ∧ p3l3Poly s' = 0 ∧
    ∀ s, 0 ≤ s → s < s' → ¬ FitsRefl (prism 3 3) cube 2 s := by
  obtain ⟨z, hl, hu, hf, a, b, hp, -⟩ := pr3_root
  exact ⟨Sh √3 z, a, b, hp, fun s hs0 hs => pr3l3_not_fitsRefl hl hu hf hs0 hs⟩

end

end PackLean.NS5L
