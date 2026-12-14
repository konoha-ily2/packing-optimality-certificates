import PackLean.NS5L.Sym
import PackLean.NS5L.Mirror
import PackLean.NS5L.PtOk

/-!
# NS5L 段 2：型 M の下界を 1 本に（2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。`side0_of_tree`（`Sym.lean`、回転の置き方で面 0）→ `side0_of_proper`
（`Mirror.lean`、鏡映込みへ）→ `prism_not_fitsRefl_two_of_side0`（`Orbit.lean`、側面 `m` 枚とふた）を
つないだもの。仮定は `s < 2L`・`L ≤ 17/10·inr m`・箱の木・点（`ptOk`）・立方体の回転（`symOk`）。
件ごとの `PrXLower.lean` はこれに数を渡すだけ。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

theorem all_getD {α : Type*} {p : α → Bool} {l : List α} {d : α} (h : l.all p = true)
    (hd : p d = true) (k : ℕ) : p (l.getD k d) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hd
  | some a =>
    simp only [Option.getD_some]
    exact (List.all_eq_true.1 h) a (List.mem_iff_getElem?.2 ⟨k, hk⟩)

/-- **型 M の下界（鏡映込み）。** 箱の木が受理され、点が `ptOk` の検査に合格し、立方体の回転が `symOk` の
検査に合格すれば、`prism m (Lnum/Lden)` 2 個は辺 `s < 2L` の立方体に入らない。 -/
theorem prism_not_fitsRefl_of_tree {m : ℕ} (hm : 3 ≤ m) {cl cu sl su : Fin m → ℤ}
    (ht : TrigTab m cl cu sl su) {r4 Lnum Lden : ℤ} (hr4 : (r4 : ℝ) / 10000 ≤ inr m) (hLd : 0 < Lden)
    {s : ℝ} (hL : 0 < (Lnum : ℝ) / Lden) (hs0 : 0 ≤ s) (hs : s < 2 * ((Lnum : ℝ) / Lden))
    (hρ : (Lnum : ℝ) / Lden ≤ 17 / 10 * inr m)
    (cfg : Cfg) (toks : List Tok) (hrun : runOk cfg toks = true) (hden : 0 < cfg.den)
    (hD : 0 < cfg.D) (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * inr m)
    (hpts : cfg.pts.all (ptOk m cl cu sl su r4 Lnum Lden cfg.D) = true)
    (hnil : ptOk m cl cu sl su r4 Lnum Lden cfg.D [] = true)
    (hsyms : cfg.syms.all symOk = true) :
    ¬ FitsRefl (prism m ((Lnum : ℝ) / Lden)) cube 2 s := by
  refine prism_not_fitsRefl_two_of_side0 hm hL hs0 hs hρ (side0_of_proper hm ?_)
  refine side0_of_tree hs0 cfg toks hrun hden hD hc hh ?_ ?_
  · intro k
    obtain ⟨x, hx, hxj⟩ := ptOk_sound ht hr4 hLd hD (all_getD (d := []) hpts hnil k)
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) hsyms (by decide +kernel) k)

/-- 回転と並進だけでも。 -/
theorem not_fits_of_not_fitsRefl {K : Set E3} {s : ℝ} (h : ¬ FitsRefl K cube 2 s) :
    ¬ Fits K cube 2 s := by
  rintro ⟨g, -, hin, hdis⟩
  exact h ⟨g, fun _ => Set.mem_univ _, hin, hdis⟩

end PackLean.NS5L
