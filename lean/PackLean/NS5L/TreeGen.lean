import PackLean.NS5L.Sym

/-!
# NS5L 段 3：箱の木から面 0 へ（駒 `K` と面の高さ `ρ` を一般に、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。`TreeSound.leafF_sound`・`Sym.side0_of_tree` は駒を `prism m L`、面の高さを
`inr m` に固定していたので、反角柱（駒を回した `K'`、面の高さ `d`）に使えるよう一般にした写し。
中身は同じ（`faceOk_sound` は元から `K` について一般）。元のファイルは直さない（直すと型 M の木を作り直す）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul)
open scoped Matrix Pointwise

noncomputable section

/-- **葉 F の健全性（一般の駒）。** -/
theorem leafF_sound_gen {K : Set E3} {ρ s : ℝ} (hs : 0 ≤ s) (cfg : Cfg) (hD : 0 < cfg.D)
    (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * ρ)
    (hpts : ∀ k, ∃ x ∈ K, ∀ j, (cfg.D : ℝ) * x j = ptOf cfg.pts k j)
    (g : Motion) (hin : g '' K ⊆ s • cube)
    {u : Fin 3 → ℝ} (hC : Charts.ChartPt (rotMat g) cfg.den 0 u) {b : UB} (hu : InB b u)
    {e : List ℤ} {ix : List ℕ} (hok : leafOk cfg b (.F e ix) = true) : g.symm 0 0 < ρ := by
  simp only [leafOk, Bool.and_eq_true] at hok
  obtain ⟨hE, hF⟩ := hok
  have hD' : (0 : ℝ) < cfg.D := by exact_mod_cast hD
  have := faceOk_sound hs hD hc g hin (ivOf e) (entriesOk_sound hC hu hE) _ _
    (fun i => hpts _) (fun i => hpts _) hF
  have h2 : (cfg.D : ℝ) * g.symm 0 0 < cfg.D * ρ := lt_of_lt_of_le this hh
  exact lt_of_mul_lt_mul_left h2 hD'.le

/-- **箱の木から面 0 へ（一般の駒）。** 検査が受理され、点が駒の中、立方体の回転が `Gc` に入れば、
回転の置き方で面 0（`x₀ ≤ ρ`）が中心を内側に置く。 -/
theorem side0_of_tree_gen {K : Set E3} {ρ s : ℝ} (hs : 0 ≤ s) (cfg : Cfg) (toks : List Tok)
    (hrun : runOk cfg toks = true) (hden : 0 < cfg.den) (hD : 0 < cfg.D)
    (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * ρ)
    (hpts : ∀ k, ∃ x ∈ K, ∀ j, (cfg.D : ℝ) * x j = ptOf cfg.pts k j)
    (hsyms : ∀ k, symM (cfg.syms.getD k idL) ∈ Gc) :
    ∀ g : Motion, IsProper g → g '' K ⊆ s • cube → g.symm 0 0 < ρ := by
  intro g hg hin
  by_contra hcon
  have hcon := not_lt.1 hcon
  obtain ⟨P0, hP0, hmax⟩ := exists_max_trace_Gc (rotMat g)
  obtain ⟨g1, hg1, hin1, hsy, hrot⟩ := transfer hg hin hP0
  have hQmax : ∀ P ∈ Gc, (P * rotMat g1).trace ≤ (rotMat g1).trace := fun P hP => by
    rw [hrot, ← Matrix.mul_assoc]
    exact hmax _ (mul_mem_Gc hP hP0)
  have H := Charts.rels_of_SO (PolyLP.rotMat_mem_SO hg1)
  have t1 := hQmax _ (symOk_sound (P := [1, 0, 0, 0, -1, 0, 0, 0, -1]) (by decide))
  have t2 := hQmax _ (symOk_sound (P := [-1, 0, 0, 0, 1, 0, 0, 0, -1]) (by decide))
  have t3 := hQmax _ (symOk_sound (P := [-1, 0, 0, 0, -1, 0, 0, 0, 1]) (by decide))
  rw [trace_symM_diag] at t1 t2 t3
  have tr : (rotMat g1).trace = rotMat g1 0 0 + rotMat g1 1 1 + rotMat g1 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  rw [tr] at t1 t2 t3
  push_cast at t1 t2 t3
  have hden' : (0 : ℝ) < cfg.den := by exact_mod_cast hden
  obtain ⟨u, hu⟩ := Charts.chart0_pt H hden' ⟨by linarith, by linarith, by linarith⟩
  have huB : InB (root cfg.den) u := by
    have hb := hu.1
    simp only [root, InB]
    push_cast
    exact ⟨hb 0, hb 1, hb 2⟩
  obtain ⟨b, ⟨t, ht⟩, hub⟩ := run_sound cfg toks hrun u huB
  cases t with
  | S a => simp [leafOk] at ht
  | D k =>
    have h1 := leafD_sound cfg hu hub ht
    have h2 := hQmax _ (hsyms k)
    linarith
  | F e ix =>
    have h1 := leafF_sound_gen hs cfg hD hc hh hpts g1 hin1 hu hub ht
    rw [hsy] at h1
    linarith

end

end PackLean.NS5L
