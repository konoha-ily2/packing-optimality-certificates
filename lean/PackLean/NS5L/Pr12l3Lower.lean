import PackLean.NS5L.Pr12l3.Run
import PackLean.NS5L.TypeM
import PackLean.NS5L.Dodec

/-!
# NS5L 段 2：pr12l3incub_n02 の下界（正十二角柱・高さ 3 を 2 個、辺 s < 6 の立方体に入らない、2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。`TypeM.prism_not_fitsRefl_of_tree` に、書き出した木
（`Pr12l3.run_ok`、`decide +kernel`）・点の検査（`ptOk`、表は `Dodec.trig12`）・立方体の回転を渡す。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
/-- 木の点 24 個はみな駒の中（整数の検査）。 -/
theorem pr12l3_pts_ok :
    Pr12l3.cfg.pts.all (ptOk 12 cl12 cu12 sl12 su12 18660 3 1 Pr12l3.cfg.D) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr12l3_nil_ok : ptOk 12 cl12 cu12 sl12 su12 18660 3 1 Pr12l3.cfg.D [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転 23 個はみな `Gc`（整数の検査）。 -/
theorem pr12l3_syms_ok : Pr12l3.cfg.syms.all symOk = true := by decide +kernel

theorem pr12l3_cfg_D : Pr12l3.cfg.D = 16777216 := rfl
theorem pr12l3_cfg_c : Pr12l3.cfg.c = 50331648 := rfl
theorem pr12l3_cfg_h : Pr12l3.cfg.h = 31304711 := rfl
theorem pr12l3_cfg_den : Pr12l3.cfg.den = 1048576 := rfl

/-- **pr12l3incub_n02 の下界。** 正十二角柱（辺 1・高さ 3）2 個は、辺 `s < 6` の立方体に入らない
（鏡映込みでも）。 -/
theorem pr12l3_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 6) :
    ¬ FitsRefl (prism 12 3) cube 2 s := by
  have e : ((3 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 3 := by norm_num
  have hr := inr12_ge
  have h := prism_not_fitsRefl_of_tree (m := 12) (by norm_num) trig12 (r4 := 18660) (Lnum := 3)
    (Lden := 1) (by push_cast; linarith) (by norm_num) (s := s) (by rw [e]; norm_num) hs0
    (by rw [e]; linarith) (by rw [e]; linarith) Pr12l3.cfg Pr12l3.toks Pr12l3.run_ok
    (by rw [pr12l3_cfg_den]; norm_num) (by rw [pr12l3_cfg_D]; norm_num)
    (by rw [pr12l3_cfg_D, pr12l3_cfg_c]; push_cast; nlinarith)
    (by rw [pr12l3_cfg_D, pr12l3_cfg_h]; push_cast; nlinarith)
    pr12l3_pts_ok pr12l3_nil_ok pr12l3_syms_ok
  rwa [e] at h

theorem pr12l3_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 6) : ¬ Fits (prism 12 3) cube 2 s :=
  not_fits_of_not_fitsRefl (pr12l3_not_fitsRefl hs0 hs)

end PackLean.NS5L
