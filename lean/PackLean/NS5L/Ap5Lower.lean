import PackLean.NS5L.Ap5.Run
import PackLean.NS5L.Ap5Num

/-!
# NS5L 段 3：ap5incub_n02 の下界（正五角反角柱 2 個は辺 `s < 2h` の立方体に入らない、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。`Anti.antiprism_not_fitsRefl_of_tree` に、書き出した木（`Ap5.run_ok`、
`decide +kernel`）・点の検査（`apPtOk`、表は `Ap5Num.ap5_tab`）・立方体の回転を渡す。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
/-- 木の点 10 個はみな `apK 4` の中（整数の検査）。 -/
theorem ap5_pts_ok : Ap5.cfg.pts.all (apPtOk 10000 Ap5.cfg.D ⟨9822, 9823⟩ ⟨1875, 1876⟩
    ⟨8506, 8507⟩ ⟨1624, 1625⟩ 6545 (csOf cl10 cu10 sl10 su10) (2 * 5)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ap5_nil_ok : apPtOk 10000 Ap5.cfg.D ⟨9822, 9823⟩ ⟨1875, 1876⟩ ⟨8506, 8507⟩ ⟨1624, 1625⟩
    6545 (csOf cl10 cu10 sl10 su10) (2 * 5) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転 23 個はみな `Gc`（整数の検査）。 -/
theorem ap5_syms_ok : Ap5.cfg.syms.all symOk = true := by decide +kernel

theorem ap5_cfg_D : Ap5.cfg.D = 16777216 := rfl
theorem ap5_cfg_c : Ap5.cfg.c = 14271554 := rfl
theorem ap5_cfg_h : Ap5.cfg.h = 12677570 := rfl
theorem ap5_cfg_den : Ap5.cfg.den = 1048576 := rfl

/-- **ap5incub_n02 の下界。** 正五角反角柱（辺 1）2 個は、辺 `s < 2h` の立方体に入らない（鏡映込みでも）。 -/
theorem ap5_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * antiH 5) :
    ¬ FitsRefl (antiprism 5) cube 2 s :=
  antiprism_not_fitsRefl_of_tree (by norm_num) hs0 hs ap5_cap Ap5.cfg Ap5.toks Ap5.run_ok
    (by rw [ap5_cfg_den]; norm_num) (by rw [ap5_cfg_D]; norm_num)
    (by rw [ap5_cfg_D, ap5_cfg_c]; push_cast; linarith [circR5_b.2, antiH5_eq])
    (by rw [ap5_cfg_D, ap5_cfg_h]; push_cast; linarith [ap5_apD])
    (fun k => apPtOk_sound (by norm_num) (by rw [ap5_cfg_D]; norm_num) ap5_tab
      (all_getD (d := []) ap5_pts_ok ap5_nil_ok k))
    ap5_syms_ok

theorem ap5_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * antiH 5) :
    ¬ Fits (antiprism 5) cube 2 s :=
  not_fits_of_not_fitsRefl (ap5_not_fitsRefl hs0 hs)

end PackLean.NS5L
