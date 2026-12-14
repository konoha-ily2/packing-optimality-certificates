import PackLean.NS5L.Ap4.Run
import PackLean.NS5L.Ap4Num

/-!
# NS5L 段 3：ap4incub_n02 の下界（正四角反角柱 2 個は辺 `s < 2h` の立方体に入らない、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。`Anti.antiprism_not_fitsRefl_of_tree` に、書き出した木（`Ap4.run_ok`、
`decide +kernel`）・点の検査（`apPtOk`、表は `Ap4Num.ap4_tab`）・立方体の回転を渡す。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
/-- 木の点 8 個はみな `apK 4` の中（整数の検査）。 -/
theorem ap4_pts_ok : Ap4.cfg.pts.all (apPtOk 10000 Ap4.cfg.D ⟨9709, 9710⟩ ⟨2391, 2392⟩
    ⟨8408, 8409⟩ ⟨2071, 2072⟩ 5075 (csOf cl8 cu8 sl8 su8) (2 * 4)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ap4_nil_ok : apPtOk 10000 Ap4.cfg.D ⟨9709, 9710⟩ ⟨2391, 2392⟩ ⟨8408, 8409⟩ ⟨2071, 2072⟩
    5075 (csOf cl8 cu8 sl8 su8) (2 * 4) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転 23 個はみな `Gc`（整数の検査）。 -/
theorem ap4_syms_ok : Ap4.cfg.syms.all symOk = true := by decide +kernel

theorem ap4_cfg_D : Ap4.cfg.D = 16777216 := rfl
theorem ap4_cfg_c : Ap4.cfg.c = 14107902 := rfl
theorem ap4_cfg_h : Ap4.cfg.h = 9830126 := rfl
theorem ap4_cfg_den : Ap4.cfg.den = 1048576 := rfl

/-- **ap4incub_n02 の下界。** 正四角反角柱（辺 1）2 個は、辺 `s < 2h` の立方体に入らない（鏡映込みでも）。 -/
theorem ap4_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * antiH 4) :
    ¬ FitsRefl (antiprism 4) cube 2 s :=
  antiprism_not_fitsRefl_of_tree (by norm_num) hs0 hs ap4_cap Ap4.cfg Ap4.toks Ap4.run_ok
    (by rw [ap4_cfg_den]; norm_num) (by rw [ap4_cfg_D]; norm_num)
    (by rw [ap4_cfg_D, ap4_cfg_c]; push_cast; linarith [antiH4_b.2])
    (by rw [ap4_cfg_D, ap4_cfg_h]; push_cast; linarith [ap4_apD])
    (fun k => apPtOk_sound (by norm_num) (by rw [ap4_cfg_D]; norm_num) ap4_tab
      (all_getD (d := []) ap4_pts_ok ap4_nil_ok k))
    ap4_syms_ok

theorem ap4_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * antiH 4) :
    ¬ Fits (antiprism 4) cube 2 s :=
  not_fits_of_not_fitsRefl (ap4_not_fitsRefl hs0 hs)

end PackLean.NS5L
