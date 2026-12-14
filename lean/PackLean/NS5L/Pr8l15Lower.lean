import PackLean.NS5L.Pr8l15.Run
import PackLean.NS5L.TypeM
import PackLean.NS5L.Oct

/-!
# NS5L 段 2：pr8l15incub_n02 の下界（正八角柱・高さ 3/2 を 2 個、辺 s < 3 の立方体に入らない、2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。`TypeM.prism_not_fitsRefl_of_tree` に、書き出した木
（`Pr8l15.run_ok`、`decide +kernel`）・点の検査（`ptOk`、表は `Oct.trig8`）・立方体の回転を渡す。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
/-- 木の点 16 個はみな駒の中（整数の検査）。 -/
theorem pr8l15_pts_ok :
    Pr8l15.cfg.pts.all (ptOk 8 cl8 cu8 sl8 su8 12071 3 2 Pr8l15.cfg.D) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr8l15_nil_ok : ptOk 8 cl8 cu8 sl8 su8 12071 3 2 Pr8l15.cfg.D [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転 23 個はみな `Gc`（整数の検査）。 -/
theorem pr8l15_syms_ok : Pr8l15.cfg.syms.all symOk = true := by decide +kernel

theorem pr8l15_cfg_D : Pr8l15.cfg.D = 16777216 := rfl
theorem pr8l15_cfg_c : Pr8l15.cfg.c = 25165824 := rfl
theorem pr8l15_cfg_h : Pr8l15.cfg.h = 20249891 := rfl
theorem pr8l15_cfg_den : Pr8l15.cfg.den = 1048576 := rfl

/-- **pr8l15incub_n02 の下界。** 正八角柱（辺 1・高さ 3/2）2 個は、辺 `s < 3` の立方体に入らない
（鏡映込みでも）。 -/
theorem pr8l15_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ¬ FitsRefl (prism 8 (3 / 2)) cube 2 s := by
  have e : ((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = 3 / 2 := by norm_num
  have hr := inr8_ge
  have h := prism_not_fitsRefl_of_tree (m := 8) (by norm_num) trig8 (r4 := 12071) (Lnum := 3)
    (Lden := 2) (by push_cast; linarith) (by norm_num) (s := s) (by rw [e]; norm_num) hs0
    (by rw [e]; linarith) (by rw [e]; linarith) Pr8l15.cfg Pr8l15.toks Pr8l15.run_ok
    (by rw [pr8l15_cfg_den]; norm_num) (by rw [pr8l15_cfg_D]; norm_num)
    (by rw [pr8l15_cfg_D, pr8l15_cfg_c]; push_cast; nlinarith)
    (by rw [pr8l15_cfg_D, pr8l15_cfg_h]; push_cast; nlinarith)
    pr8l15_pts_ok pr8l15_nil_ok pr8l15_syms_ok
  rwa [e] at h

theorem pr8l15_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) : ¬ Fits (prism 8 (3 / 2)) cube 2 s :=
  not_fits_of_not_fitsRefl (pr8l15_not_fitsRefl hs0 hs)

end PackLean.NS5L
