import PackLean.NS5L.FaceSound
import PackLean.NS5L.Tree
import PackLean.Formal.BoxTree
import PackLean.Formal.Charts

/-!
# NS5L 段 1：箱の木の健全性（チャート 0 の点から葉へ、2026-12-02）

設計 `plan/NS5L_design.md` 11 節。`Tree.runOk cfg toks = true` なら、根の箱 `[-den, den]³` のどの点 `u` も
受理された葉の箱に入る（`run_sound`、`Formal/BoxTree.run_cover` に乗せる）。葉の意味：

* `ChartPt R den 0 u`（`Formal/Charts`、四元数 `(den, u)` が `R` を与える）から、`entryOk` の仮定
  （`N > 0`・`N R i j = quadE q (rqTerms i j)`）への橋渡し（`chart_facts`・`entriesOk_sound`）。
* 葉 `F`：置き方 `g` の行列が `R` なら、面 0 が中心を内側に置く（`leafF_sound`）。
* 葉 `D m`：`tr R < tr(P_m R)`（`leafD_sound`、`P_m` は `cfg.syms` の `m` 番の行列 `symM`）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise

noncomputable section

/-! ## 1. 箱と木の歩み -/

/-- 点 `u` が箱 `b` に入る。 -/
def InB (b : UB) (u : Fin 3 → ℝ) : Prop :=
  ((b.l0 : ℝ) ≤ u 0 ∧ u 0 ≤ b.h0) ∧ ((b.l1 : ℝ) ≤ u 1 ∧ u 1 ≤ b.h1) ∧
    ((b.l2 : ℝ) ≤ u 2 ∧ u 2 ≤ b.h2)

/-- 割った 2 つの箱は元の箱を覆う。 -/
theorem inB_split (b : UB) (a : ℕ) (u : Fin 3 → ℝ) (h : InB b u) :
    InB (b.lower a) u ∨ InB (b.upper a) u := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := h
  rcases a with _ | _ | a
  · rcases le_total (u 0) (((b.l0 + b.h0) / 2 : ℤ) : ℝ) with hm | hm
    · exact Or.inl ⟨⟨h0, hm⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    · exact Or.inr ⟨⟨hm, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
  · rcases le_total (u 1) (((b.l1 + b.h1) / 2 : ℤ) : ℝ) with hm | hm
    · exact Or.inl ⟨⟨h0, h0'⟩, ⟨h1, hm⟩, ⟨h2, h2'⟩⟩
    · exact Or.inr ⟨⟨h0, h0'⟩, ⟨hm, h1'⟩, ⟨h2, h2'⟩⟩
  · rcases le_total (u 2) (((b.l2 + b.h2) / 2 : ℤ) : ℝ) with hm | hm
    · exact Or.inl ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, hm⟩⟩
    · exact Or.inr ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨hm, h2'⟩⟩

theorem step_nil (cfg : Cfg) (s : St) (t : Tok) (h : s.stack = []) : step cfg s t = ⟨[], false⟩ := by
  unfold step; rw [h]

theorem step_S (cfg : Cfg) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest) (a : ℕ) :
    step cfg s (.S a) = ⟨b.lower a :: b.upper a :: rest, s.ok⟩ := by
  unfold step; rw [h]

theorem step_D (cfg : Cfg) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest) (m : ℕ) :
    step cfg s (.D m) = ⟨rest, s.ok && leafOk cfg b (.D m)⟩ := by
  unfold step; rw [h]

theorem step_F (cfg : Cfg) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest)
    (e : List ℤ) (ix : List ℕ) :
    step cfg s (.F e ix) = ⟨rest, s.ok && leafOk cfg b (.F e ix)⟩ := by
  unfold step; rw [h]

theorem step_alive (cfg : Cfg) (s : St) (t : Tok) (h : (step cfg s t).ok = true) : s.ok = true := by
  rcases hs : s.stack with _ | ⟨b, rest⟩
  · rw [step_nil cfg s t hs] at h; exact absurd h (by decide)
  · cases t with
    | S a => rw [step_S cfg s hs] at h; exact h
    | D m => rw [step_D cfg s hs, Bool.and_eq_true] at h; exact h.1
    | F e ix => rw [step_F cfg s hs, Bool.and_eq_true] at h; exact h.1

theorem step_spec (cfg : Cfg) :
    BoxTree.StepSpec (step cfg) St.stack (fun s => s.ok = true) InB
      (fun b => ∃ t, leafOk cfg b t = true) := by
  intro s t b rest hs ha
  cases t with
  | S a =>
    rw [step_S cfg s hs]
    dsimp only
    exact BoxTree.spec_split2 (rest := rest) (Good := fun b => ∃ t, leafOk cfg b t = true) rfl
      (inB_split b a)
  | D m =>
    rw [step_D cfg s hs] at ha ⊢
    rw [Bool.and_eq_true] at ha
    dsimp only
    exact BoxTree.spec_leaf (rest := rest) (In := InB) (Good := fun b => ∃ t, leafOk cfg b t = true)
      rfl ⟨.D m, ha.2⟩
  | F e ix =>
    rw [step_F cfg s hs] at ha ⊢
    rw [Bool.and_eq_true] at ha
    dsimp only
    exact BoxTree.spec_leaf (rest := rest) (In := InB) (Good := fun b => ∃ t, leafOk cfg b t = true)
      rfl ⟨.F e ix, ha.2⟩

/-- **木の健全性。** 検査が受理されれば、根の箱のどの点も受理された葉の箱に入る。 -/
theorem run_sound (cfg : Cfg) (toks : List Tok) (h : runOk cfg toks = true) (u : Fin 3 → ℝ)
    (hu : InB (root cfg.den) u) : ∃ b, (∃ t, leafOk cfg b t = true) ∧ InB b u := by
  simp only [runOk, Bool.and_eq_true, List.isEmpty_iff] at h
  exact BoxTree.run_cover (step cfg) St.stack (fun s => s.ok = true) InB _
    (fun s t => step_alive cfg s t) (step_spec cfg) toks _ h.1 h.2 u
    ⟨_, List.mem_singleton_self _, hu⟩

/-! ## 2. チャート 0 の点から `entryOk` の仮定へ -/

/-- チャート 0 の四元数 `(den, u₀, u₁, u₂)`。 -/
def qv (den : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ := ![den, u 0, u 1, u 2]

theorem qv_mem {den : ℤ} {b : UB} {u : Fin 3 → ℝ} (hu : InB b u) :
    ∀ a, IvMem (qv den u a) (qBox den b a) := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hu
  intro a
  fin_cases a
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨h0, h0'⟩
  · exact ⟨h1, h1'⟩
  · exact ⟨h2, h2'⟩

/-- `ChartPt R den 0 u` の中身：`N = |q|² > 0` と `N R i j = quadE q (rqTerms i j)`。 -/
theorem chart_facts {R : M3} {den : ℝ} {u : Fin 3 → ℝ} (hC : Charts.ChartPt R den 0 u) :
    0 < quadE (qv den u) nTerms ∧
      ∀ i j, quadE (qv den u) (rqTerms i j) = quadE (qv den u) nTerms * R i j := by
  simp only [Charts.ChartPt, QuadSem.chq, List.getD_cons_zero, List.getD_cons_succ] at hC
  obtain ⟨_, hN, hl⟩ := hC
  have eN : quadE (qv den u) nTerms = den ^ 2 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [quadE_nTerms]; simp [qv]
  refine ⟨eN ▸ hN, fun i j => ?_⟩
  rw [quadE_rqTerms, eN]
  have e0 : qv den u 0 = den := rfl
  have e1 : qv den u 1 = u 0 := rfl
  have e2 : qv den u 2 = u 1 := rfl
  have e3 : qv den u 3 = u 2 := rfl
  rw [e0, e1, e2, e3, hl]
  fin_cases i <;> fin_cases j <;> rfl

/-- 1 成分の区間（`entryOk`）を、チャート 0 の点の回転について。 -/
theorem entry_of_chart {R : M3} {den : ℤ} {u : Fin 3 → ℝ} (hC : Charts.ChartPt R den 0 u)
    {b : UB} (hu : InB b u) {D lo hi : ℤ} {i j : Fin 3}
    (hok : entryOk (qBox den b) D lo hi i j = true) : IvMem (D * R i j) ⟨lo, hi⟩ := by
  obtain ⟨hN, hP⟩ := chart_facts hC
  exact entryOk_sound (qv_mem hu) hN (hP i j).symm hok

/-- 9 成分とも。 -/
theorem entriesOk_sound {R : M3} {den : ℤ} {u : Fin 3 → ℝ} (hC : Charts.ChartPt R den 0 u)
    {b : UB} (hu : InB b u) {D : ℤ} {Riv : Fin 3 → Fin 3 → Iv}
    (h : entriesOk (qBox den b) D Riv = true) : ∀ i j, IvMem (D * R i j) (Riv i j) := by
  simp only [entriesOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := h
  intro i j
  fin_cases i <;> fin_cases j
  · exact entry_of_chart hC hu h00
  · exact entry_of_chart hC hu h01
  · exact entry_of_chart hC hu h02
  · exact entry_of_chart hC hu h10
  · exact entry_of_chart hC hu h11
  · exact entry_of_chart hC hu h12
  · exact entry_of_chart hC hu h20
  · exact entry_of_chart hC hu h21
  · exact entry_of_chart hC hu h22

/-! ## 3. 葉 F：面 0 -/

/-- **葉 F の健全性。** 置き方 `g` の行列がチャート 0 の点 `u`（箱 `b` の中）の回転で、`F` の葉が受理され、
駒の点が駒の中、`D s/2 ≤ c`、`h ≤ D ρ` なら、`g` が入るとき `(g⁻¹ 0)₀ < ρ`。 -/
theorem leafF_sound {m : ℕ} {L s : ℝ} (hs : 0 ≤ s) (cfg : Cfg) (hD : 0 < cfg.D)
    (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * inr m)
    (hpts : ∀ k, ∃ x ∈ prism m L, ∀ j, (cfg.D : ℝ) * x j = ptOf cfg.pts k j)
    (g : Motion) (hin : g '' prism m L ⊆ s • cube)
    {u : Fin 3 → ℝ} (hC : Charts.ChartPt (rotMat g) cfg.den 0 u) {b : UB} (hu : InB b u)
    {e : List ℤ} {ix : List ℕ} (hok : leafOk cfg b (.F e ix) = true) : g.symm 0 0 < inr m := by
  simp only [leafOk, Bool.and_eq_true] at hok
  obtain ⟨hE, hF⟩ := hok
  exact prism_face0_of_faceOk hs hD hc hh g hin (ivOf e) (entriesOk_sound hC hu hE) _ _
    (fun i => hpts _) (fun i => hpts _) hF

/-! ## 4. 葉 D：トレース -/

/-- 9 個の整数（行ごと）の行列。 -/
def symM (P : List ℤ) : M3 := Matrix.of fun i j => ((P.getD (3 * i.val + j.val) 0 : ℤ) : ℝ)

theorem quadE_symTerms {R : M3} {den : ℝ} {u : Fin 3 → ℝ} (hC : Charts.ChartPt R den 0 u)
    (P : List ℤ) :
    quadE (qv den u) (symTerms P) = quadE (qv den u) nTerms * ((symM P * R).trace - R.trace) := by
  obtain ⟨_, hP⟩ := chart_facts hC
  simp only [symTerms, quadE_append, quadE_sc, hP]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, symM, Matrix.of_apply]
  norm_num
  ring

/-- **葉 D の健全性。** -/
theorem leafD_sound {R : M3} (cfg : Cfg) {u : Fin 3 → ℝ} (hC : Charts.ChartPt R cfg.den 0 u)
    {b : UB} (hu : InB b u) {m : ℕ} (hok : leafOk cfg b (.D m) = true) :
    R.trace < (symM (cfg.syms.getD m idL) * R).trace := by
  simp only [leafOk, decide_eq_true_eq] at hok
  obtain ⟨hN, _⟩ := chart_facts hC
  have h1 := quadLo_le (qv_mem (den := cfg.den) hu) (symTerms (cfg.syms.getD m idL))
  rw [quadE_symTerms hC] at h1
  have h2 : (0 : ℝ) < quadLo (qBox cfg.den b) (symTerms (cfg.syms.getD m idL)) := by exact_mod_cast hok
  have h3 : 0 < quadE (qv cfg.den u) nTerms *
      ((symM (cfg.syms.getD m idL) * R).trace - R.trace) := lt_of_lt_of_le h2 h1
  have := (pos_iff_pos_of_mul_pos h3).1 hN
  linarith

end

end PackLean.NS5L
