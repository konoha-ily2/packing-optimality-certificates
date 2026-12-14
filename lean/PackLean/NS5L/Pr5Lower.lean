import PackLean.NS5L.Pr5.Run
import PackLean.NS5L.Sym
import PackLean.NS5L.Pent
import PackLean.NS5L.Mirror

/-!
# NS5L 段 1：pr5incub_n02 の下界（正五角柱・高さ 1 を 2 個、辺 s < 2 の立方体に入らない、2026-12-02）

設計 `plan/NS5L_design.md` 11 節。部品：

* `Pr5.run_ok`（書き出した箱の木、`decide +kernel`）・`side0_of_tree`（`Sym.lean`）：回転の置き方で、
  入れば面 0 が中心を内側に置く。
* `pts_ok`・`pt5Ok_sound`（`Pent.lean`）：木の点 10 個は駒の中。`syms_ok`・`symOk_sound`：立方体の回転 23 個。
* `pr5_not_fitsRefl_of_proper_side0`（`Mirror.lean`）：鏡映込みへ。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open scoped Pointwise

theorem getD_all {α : Type*} {p : α → Bool} {l : List α} {d : α} (h : l.all p = true)
    (hd : p d = true) (k : ℕ) : p (l.getD k d) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hd
  | some a =>
    simp only [Option.getD_some]
    exact (List.all_eq_true.1 h) a (List.mem_iff_getElem?.2 ⟨k, hk⟩)

set_option maxRecDepth 100000 in
/-- 木の点 10 個はみな駒の中（整数の検査）。 -/
theorem pts_ok : Pr5.cfg.pts.all (pt5Ok Pr5.cfg.D) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転 23 個はみな `Gc`（整数の検査）。 -/
theorem syms_ok : Pr5.cfg.syms.all symOk = true := by decide +kernel

theorem pr5_cfg_D : Pr5.cfg.D = 16777216 := rfl
theorem pr5_cfg_c : Pr5.cfg.c = 16777216 := rfl
theorem pr5_cfg_h : Pr5.cfg.h = 11543928 := rfl
theorem pr5_cfg_den : Pr5.cfg.den = 1048576 := rfl

/-- **pr5 の面 0。** 辺 `s ≤ 2` の立方体に回転の置き方で入れば、面 0 が中心を内側に置く。 -/
theorem pr5_side0 {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    ∀ g : Motion, IsProper g → g '' prism 5 1 ⊆ s • cube → g.symm 0 0 < inr 5 := by
  refine side0_of_tree hs Pr5.cfg Pr5.toks Pr5.run_ok (by rw [pr5_cfg_den]; norm_num)
    (by rw [pr5_cfg_D]; norm_num) ?_ ?_ ?_ ?_
  · rw [pr5_cfg_D, pr5_cfg_c]; push_cast; nlinarith
  · rw [pr5_cfg_D, pr5_cfg_h]; push_cast; nlinarith [inr5_ge]
  · intro k
    obtain ⟨x, hx, hxj⟩ := pt5Ok_sound (by rw [pr5_cfg_D]; norm_num)
      (getD_all (d := []) pts_ok (by decide +kernel) k)
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (getD_all (d := idL) syms_ok (by decide +kernel) k)

/-- **pr5incub_n02 の下界（鏡映込み）。** 正五角柱（辺 1・高さ 1）2 個は、辺 `s < 2` の立方体に入らない。 -/
theorem pr5_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2) :
    ¬ FitsRefl (prism 5 1) cube 2 s :=
  pr5_not_fitsRefl_of_proper_side0 hs0 hs (pr5_side0 hs0 hs.le)

/-- 回転と並進だけでも。 -/
theorem pr5_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2) : ¬ Fits (prism 5 1) cube 2 s := by
  rintro ⟨g, -, hin, hdis⟩
  exact pr5_not_fitsRefl hs0 hs ⟨g, fun _ => Set.mem_univ _, hin, hdis⟩

end PackLean.NS5L
