import PackLean.NS5L.Pr6l15.Run
import PackLean.NS5L.Hex

/-!
# NS5L 段 3：pr6l15incub_n02 の下界（正六角柱・高さ 3/2 を 2 個、辺 s < 3 の立方体に入らない、2026-12-04）

設計 `plan/NS5L_design.md` 17 節。`Hex.prism6_not_fitsRefl_of_tree`（ふたは `CapHex.cap_face_hex`）に、
書き出した木（`Pr6l15.run_ok`、区切り 22 本の `decide +kernel`）・点の検査（`ptOk`、表は `Hex.trig6`）・
立方体の回転を渡す。`Pr8l15Lower.lean` の写しで数だけ替えたもの。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
/-- 木の点はみな駒の中（整数の検査）。 -/
theorem pr6l15_pts_ok :
    Pr6l15.cfg.pts.all (ptOk 6 cl6 cu6 sl6 su6 8660 3 2 Pr6l15.cfg.D) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr6l15_nil_ok : ptOk 6 cl6 cu6 sl6 su6 8660 3 2 Pr6l15.cfg.D [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転はみな `Gc`（整数の検査）。 -/
theorem pr6l15_syms_ok : Pr6l15.cfg.syms.all symOk = true := by decide +kernel

theorem pr6l15_cfg_D : Pr6l15.cfg.D = 16777216 := rfl
theorem pr6l15_cfg_c : Pr6l15.cfg.c = 25165824 := rfl
theorem pr6l15_cfg_h : Pr6l15.cfg.h = 14527495 := rfl
theorem pr6l15_cfg_den : Pr6l15.cfg.den = 1048576 := rfl

/-- **pr6l15incub_n02 の下界。** 正六角柱（辺 1・高さ 3/2）2 個は、辺 `s < 3` の立方体に入らない
（鏡映込みでも）。 -/
theorem pr6l15_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ¬ FitsRefl (prism 6 (3 / 2)) cube 2 s := by
  have e : ((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = 3 / 2 := by norm_num
  have hr := inr6_ge
  have h := prism6_not_fitsRefl_of_tree trig6 (r4 := 8660) (Lnum := 3)
    (Lden := 2) (by push_cast; linarith) (by norm_num) (s := s) (by rw [e]; norm_num)
    (by rw [e]) hs0 (by rw [e]; linarith) Pr6l15.cfg Pr6l15.toks Pr6l15.run_ok
    (by rw [pr6l15_cfg_den]; norm_num) (by rw [pr6l15_cfg_D]; norm_num)
    (by rw [pr6l15_cfg_D, pr6l15_cfg_c]; push_cast; nlinarith)
    (by rw [pr6l15_cfg_D, pr6l15_cfg_h]; push_cast; nlinarith)
    pr6l15_pts_ok pr6l15_nil_ok pr6l15_syms_ok
  rwa [e] at h

theorem pr6l15_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) : ¬ Fits (prism 6 (3 / 2)) cube 2 s :=
  not_fits_of_not_fitsRefl (pr6l15_not_fitsRefl hs0 hs)

end PackLean.NS5L
