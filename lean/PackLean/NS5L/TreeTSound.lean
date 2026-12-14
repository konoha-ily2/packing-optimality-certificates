import PackLean.NS5L.TreeT
import PackLean.NS5L.TreeWSound

/-!
# NS5L：幅の葉 W・一次式の葉 T を足した箱の木の健全性（2026-12-07、課題 NS5Lp5）

設計 `plan/NS5L_design.md` 31.4 節。`TreeWSound.lean` の写し。葉の意味：

* `D`・`F`：`TreeSound.leafD_sound`・`TreeGen.leafF_sound_gen` をそのまま。
* `W i p q`：`TreeWSound.leafW_sound` をそのまま（`CfgW` に包み直すだけ、検査の式は同じ）。
* `T i k`（`leafT_sound`）：箱の上の回転で、`lins[k]`（空でない）のどの行 `[v₀, v₁, v₂, t]` も
  `Σⱼ vⱼ · R i j > t`。点も容器も出てこない。

組み立て `side0_of_treeT`：`side0_of_treeW` の写しで、葉 T では仮定 `hT`（その一次式が成り立つ置き方は
入らない。件ごとに幅の谷の補題 `Valley.lean` で示す）を呼ぶ。`hT` は入る置き方の全部についての主張なので、
対称で移した後の置き方にそのまま使える（像の表は要らない）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise

noncomputable section

/-! ## 1. 木の歩み -/

theorem stepT_nil (cfg : CfgT) (s : St) (t : TokT) (h : s.stack = []) :
    stepT cfg s t = ⟨[], false⟩ := by
  unfold stepT; rw [h]

theorem stepT_S (cfg : CfgT) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest) (a : ℕ) :
    stepT cfg s (.S a) = ⟨b.lower a :: b.upper a :: rest, s.ok⟩ := by
  unfold stepT; rw [h]

theorem stepT_leaf (cfg : CfgT) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest)
    (t : TokT) (ht : ∀ a, t ≠ .S a) :
    stepT cfg s t = ⟨rest, s.ok && leafOkT cfg b t⟩ := by
  unfold stepT; rw [h]
  cases t with
  | S a => exact absurd rfl (ht a)
  | _ => rfl

theorem stepT_alive (cfg : CfgT) (s : St) (t : TokT) (h : (stepT cfg s t).ok = true) :
    s.ok = true := by
  rcases hs : s.stack with _ | ⟨b, rest⟩
  · rw [stepT_nil cfg s t hs] at h; exact absurd h (by decide)
  · cases t with
    | S a => rw [stepT_S cfg s hs] at h; exact h
    | D m => rw [stepT_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | F e ix => rw [stepT_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | W i p q => rw [stepT_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | T i k => rw [stepT_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1

theorem stepT_spec (cfg : CfgT) :
    BoxTree.StepSpec (stepT cfg) St.stack (fun s => s.ok = true) InB
      (fun b => ∃ t, leafOkT cfg b t = true) := by
  intro s t b rest hs ha
  by_cases hS : ∃ a, t = .S a
  · obtain ⟨a, rfl⟩ := hS
    rw [stepT_S cfg s hs]
    dsimp only
    exact BoxTree.spec_split2 (rest := rest) (Good := fun b => ∃ t, leafOkT cfg b t = true) rfl
      (inB_split b a)
  · push_neg at hS
    rw [stepT_leaf cfg s hs t hS] at ha ⊢
    rw [Bool.and_eq_true] at ha
    dsimp only
    exact BoxTree.spec_leaf (rest := rest) (In := InB) (Good := fun b => ∃ t, leafOkT cfg b t = true)
      rfl ⟨t, ha.2⟩

/-- **木の健全性。** 検査が受理されれば、根の箱のどの点も受理された葉の箱に入る。 -/
theorem runT_sound (cfg : CfgT) (toks : List TokT) (h : runOkT cfg toks = true) (u : Fin 3 → ℝ)
    (hu : InB (root cfg.base.den) u) : ∃ b, (∃ t, leafOkT cfg b t = true) ∧ InB b u := by
  simp only [runOkT, Bool.and_eq_true, List.isEmpty_iff] at h
  exact BoxTree.run_cover (stepT cfg) St.stack (fun s => s.ok = true) InB _
    (fun s t => stepT_alive cfg s t) (stepT_spec cfg) toks _ h.1 h.2 u
    ⟨_, List.mem_singleton_self _, hu⟩

/-! ## 2. 葉 T：一次式 -/

/-- 行 `[v₀, v₁, v₂, t]` の一次式 `Σⱼ vⱼ · R i j > t`。 -/
def RowGt (g : Motion) (i : Fin 3) (row : List ℤ) : Prop :=
  ((row.getD 3 0 : ℤ) : ℝ) < (row.getD 0 0 : ℤ) * rotMat g i 0 + (row.getD 1 0 : ℤ) * rotMat g i 1
    + (row.getD 2 0 : ℤ) * rotMat g i 2

/-- **葉 T の健全性。** 受理なら `i < 3`、`lins[k]` は空でなく、箱の上の回転でどの行の一次式も成り立つ。 -/
theorem leafT_sound (cfg : CfgT) (g : Motion)
    {u : Fin 3 → ℝ} (hC : Charts.ChartPt (rotMat g) cfg.base.den 0 u) {b : UB} (hu : InB b u)
    {i k : ℕ} (hok : leafOkT cfg b (.T i k) = true) :
    ∃ hi : i < 3, cfg.lins.getD k [] ≠ [] ∧ ∀ row ∈ cfg.lins.getD k [], RowGt g ⟨i, hi⟩ row := by
  simp only [leafOkT] at hok
  split_ifs at hok with hi
  refine ⟨hi, ?_⟩
  obtain ⟨hne, hall⟩ : cfg.lins.getD k [] ≠ [] ∧
      (cfg.lins.getD k []).all (rowOkT (qBox cfg.base.den b) ⟨i, hi⟩) = true := by
    generalize cfg.lins.getD k [] = rows at hok
    cases rows with
    | nil => exact (Bool.false_ne_true hok).elim
    | cons r rs => exact ⟨List.cons_ne_nil _ _, hok⟩
  refine ⟨hne, fun row hrow => ?_⟩
  have h := List.all_eq_true.1 hall row hrow
  simp only [rowOkT, decide_eq_true_eq] at h
  obtain ⟨hN, hP⟩ := chart_facts hC
  have h1 := quadLo_le (qv_mem (den := cfg.base.den) hu) (linTermsT row ⟨i, hi⟩)
  have e : quadE (qv (cfg.base.den : ℝ) u) (linTermsT row ⟨i, hi⟩)
      = quadE (qv (cfg.base.den : ℝ) u) nTerms *
        ((row.getD 0 0 : ℤ) * rotMat g ⟨i, hi⟩ 0 + (row.getD 1 0 : ℤ) * rotMat g ⟨i, hi⟩ 1 +
          (row.getD 2 0 : ℤ) * rotMat g ⟨i, hi⟩ 2 - (row.getD 3 0 : ℤ)) := by
    simp only [linTermsT, quadE_append, quadE_sc, hP]
    push_cast
    ring
  rw [e] at h1
  have h2 : (0 : ℝ) < quadLo (qBox cfg.base.den b) (linTermsT row ⟨i, hi⟩) := by
    exact_mod_cast h
  have h3 := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le h2 h1)).1 hN
  unfold RowGt
  linarith

/-! ## 3. 組み立て -/

/-- **箱の木から面 0 へ（幅の葉・一次式の葉つき）。** 検査が受理され、点が駒の中、立方体の回転が `Gc` に入り、
葉 T の一次式が成り立つ置き方は入らない（`hT`）なら、回転の置き方で面 0（`x₀ < ρ`）が中心を内側に置く。 -/
theorem side0_of_treeT {K : Set E3} {ρ s : ℝ} (hs : 0 ≤ s) (cfg : CfgT) (toks : List TokT)
    (hrun : runOkT cfg toks = true) (hden : 0 < cfg.base.den) (hD : 0 < cfg.base.D)
    (hc : (cfg.base.D : ℝ) * s / 2 ≤ cfg.base.c) (hh : (cfg.base.h : ℝ) ≤ cfg.base.D * ρ)
    (hpts : ∀ k, ∃ x ∈ K, ∀ j, (cfg.base.D : ℝ) * x j = ptOf cfg.base.pts k j)
    (hsyms : ∀ k, symM (cfg.base.syms.getD k idL) ∈ Gc)
    (hT : ∀ (k : ℕ) (g : Motion) (i : Fin 3), g '' K ⊆ s • cube → cfg.lins.getD k [] ≠ [] →
      (∀ row ∈ cfg.lins.getD k [], RowGt g i row) → False) :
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
  have hden' : (0 : ℝ) < cfg.base.den := by exact_mod_cast hden
  obtain ⟨u, hu⟩ := Charts.chart0_pt H hden' ⟨by linarith, by linarith, by linarith⟩
  have huB : InB (root cfg.base.den) u := by
    have hb := hu.1
    simp only [root, InB]
    push_cast
    exact ⟨hb 0, hb 1, hb 2⟩
  obtain ⟨b, ⟨t, ht⟩, hub⟩ := runT_sound cfg toks hrun u huB
  cases t with
  | S a => simp [leafOkT] at ht
  | D k =>
    have h1 := leafD_sound cfg.base hu hub ht
    have h2 := hQmax _ (hsyms k)
    linarith
  | F e ix =>
    have h1 := leafF_sound_gen hs cfg.base hD hc hh hpts g1 hin1 hu hub ht
    rw [hsy] at h1
    linarith
  | W i p q =>
    exact leafW_sound (i := i) (p := p) (q := q) hs (⟨cfg.base, 0, 0, []⟩ : CfgW) hD hc hpts g1 hin1
      hu hub ht
  | T i k =>
    obtain ⟨hi, hne, hrows⟩ := leafT_sound cfg g1 hu hub ht
    exact hT k g1 ⟨i, hi⟩ hin1 hne hrows

end

end PackLean.NS5L
