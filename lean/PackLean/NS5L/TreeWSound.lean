import PackLean.NS5L.TreeW
import PackLean.NS5L.TreeGen

/-!
# NS5L 段 5：幅の葉 W・近傍の葉 N を足した箱の木の健全性（2026-12-05）

設計 `plan/NS5L_design.md` 18.2 節。葉の意味：

* `D`・`F`：`TreeSound.leafD_sound`・`TreeGen.leafF_sound_gen` をそのまま。
* `W i p q`（`leafW_sound`）：駒の点 `p`・`q` について、箱の上の全部の回転で `(R(x_p − x_q))ᵢ > 2c/D ≥ s`。
  容器の中では `|(g x)ᵢ| ≤ s/2` なので矛盾（入らない）。
* `N k`（`leafN_sound`）：四元数 `q = (den, u)` が `NearR rn rd (nears k) q`（`U = L q` で `U₀ > 0`・
  `|rd Uᵢ| < rn U₀`）を満たす。像 `k` の近くであることの意味づけ（18.4 節の L8）は別の補題。

組み立て `side0_of_treeW`：`TreeGen.side0_of_tree_gen` の写しで、近傍の葉では仮定 `hnear`（近傍の定理）を呼ぶ。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise

noncomputable section

/-! ## 1. 木の歩み -/

theorem stepW_nil (cfg : CfgW) (s : St) (t : TokW) (h : s.stack = []) :
    stepW cfg s t = ⟨[], false⟩ := by
  unfold stepW; rw [h]

theorem stepW_S (cfg : CfgW) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest) (a : ℕ) :
    stepW cfg s (.S a) = ⟨b.lower a :: b.upper a :: rest, s.ok⟩ := by
  unfold stepW; rw [h]

theorem stepW_leaf (cfg : CfgW) (s : St) {b : UB} {rest : List UB} (h : s.stack = b :: rest)
    (t : TokW) (ht : ∀ a, t ≠ .S a) :
    stepW cfg s t = ⟨rest, s.ok && leafOkW cfg b t⟩ := by
  unfold stepW; rw [h]
  cases t with
  | S a => exact absurd rfl (ht a)
  | _ => rfl

theorem stepW_alive (cfg : CfgW) (s : St) (t : TokW) (h : (stepW cfg s t).ok = true) :
    s.ok = true := by
  rcases hs : s.stack with _ | ⟨b, rest⟩
  · rw [stepW_nil cfg s t hs] at h; exact absurd h (by decide)
  · cases t with
    | S a => rw [stepW_S cfg s hs] at h; exact h
    | D m => rw [stepW_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | F e ix => rw [stepW_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | W i p q => rw [stepW_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | N k => rw [stepW_leaf cfg s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1

theorem stepW_spec (cfg : CfgW) :
    BoxTree.StepSpec (stepW cfg) St.stack (fun s => s.ok = true) InB
      (fun b => ∃ t, leafOkW cfg b t = true) := by
  intro s t b rest hs ha
  by_cases hS : ∃ a, t = .S a
  · obtain ⟨a, rfl⟩ := hS
    rw [stepW_S cfg s hs]
    dsimp only
    exact BoxTree.spec_split2 (rest := rest) (Good := fun b => ∃ t, leafOkW cfg b t = true) rfl
      (inB_split b a)
  · push_neg at hS
    rw [stepW_leaf cfg s hs t hS] at ha ⊢
    rw [Bool.and_eq_true] at ha
    dsimp only
    exact BoxTree.spec_leaf (rest := rest) (In := InB) (Good := fun b => ∃ t, leafOkW cfg b t = true)
      rfl ⟨t, ha.2⟩

/-- **木の健全性。** 検査が受理されれば、根の箱のどの点も受理された葉の箱に入る。 -/
theorem runW_sound (cfg : CfgW) (toks : List TokW) (h : runOkW cfg toks = true) (u : Fin 3 → ℝ)
    (hu : InB (root cfg.base.den) u) : ∃ b, (∃ t, leafOkW cfg b t = true) ∧ InB b u := by
  simp only [runOkW, Bool.and_eq_true, List.isEmpty_iff] at h
  exact BoxTree.run_cover (stepW cfg) St.stack (fun s => s.ok = true) InB _
    (fun s t => stepW_alive cfg s t) (stepW_spec cfg) toks _ h.1 h.2 u
    ⟨_, List.mem_singleton_self _, hu⟩

/-! ## 2. 葉 W：幅 -/

/-- **葉 W の健全性。** 幅の葉が受理され、点が駒の中、`D s/2 ≤ c` なら、`g` は駒を辺 `s` の容器に入れない。 -/
theorem leafW_sound {K : Set E3} {s : ℝ} (hs : 0 ≤ s) (cfg : CfgW) (hD : 0 < cfg.base.D)
    (hc : (cfg.base.D : ℝ) * s / 2 ≤ cfg.base.c)
    (hpts : ∀ k, ∃ x ∈ K, ∀ j, (cfg.base.D : ℝ) * x j = ptOf cfg.base.pts k j)
    (g : Motion) (hin : g '' K ⊆ s • cube)
    {u : Fin 3 → ℝ} (hC : Charts.ChartPt (rotMat g) cfg.base.den 0 u) {b : UB} (hu : InB b u)
    {i : ℕ} {p q : ℕ} (hok : leafOkW cfg b (.W i p q) = true) : False := by
  simp only [leafOkW] at hok
  split_ifs at hok with hi
  rw [decide_eq_true_eq] at hok
  set i' : Fin 3 := ⟨i, hi⟩
  obtain ⟨hN, hP⟩ := chart_facts hC
  set qq := qv (cfg.base.den : ℝ) u
  set P := ptOf cfg.base.pts p
  set Q := ptOf cfg.base.pts q
  have h1 := quadLo_le (qv_mem (den := cfg.base.den) hu) (widthTerms cfg.base.c P Q i')
  have e : quadE qq (widthTerms cfg.base.c P Q i') = quadE qq nTerms *
      ((P 0 - Q 0 : ℤ) * rotMat g i' 0 + (P 1 - Q 1 : ℤ) * rotMat g i' 1 +
        (P 2 - Q 2 : ℤ) * rotMat g i' 2 - 2 * cfg.base.c) := by
    simp only [widthTerms, quadE_append, quadE_sc, hP]
    push_cast
    ring
  rw [e] at h1
  have h2 : (0 : ℝ) < quadLo (qBox cfg.base.den b) (widthTerms cfg.base.c P Q i') := by
    exact_mod_cast hok
  have h3 := (pos_iff_pos_of_mul_pos (lt_of_lt_of_le h2 h1)).1 hN
  -- 点と容器
  obtain ⟨xp, hxpK, hxp⟩ := hpts p
  obtain ⟨xq, hxqK, hxq⟩ := hpts q
  have ap := abs_le_of_mem_smul_cube hs (hin ⟨xp, hxpK, rfl⟩) i'
  have aq := abs_le_of_mem_smul_cube hs (hin ⟨xq, hxqK, rfl⟩) i'
  rw [motion_apply_coord] at ap aq
  simp only [Fin.sum_univ_three] at ap aq
  have hD' : (0 : ℝ) < cfg.base.D := by exact_mod_cast hD
  have ep : ∀ j, ((P j : ℤ) : ℝ) = cfg.base.D * xp j := fun j => (hxp j).symm
  have eq : ∀ j, ((Q j : ℤ) : ℝ) = cfg.base.D * xq j := fun j => (hxq j).symm
  push_cast at h3
  rw [ep 0, ep 1, ep 2, eq 0, eq 1, eq 2] at h3
  have hw : (cfg.base.D : ℝ) * (rotMat g i' 0 * xp 0 + rotMat g i' 1 * xp 1 + rotMat g i' 2 * xp 2
      - (rotMat g i' 0 * xq 0 + rotMat g i' 1 * xq 1 + rotMat g i' 2 * xq 2)) > 2 * cfg.base.c := by
    nlinarith
  rw [abs_le] at ap aq
  have hle : rotMat g i' 0 * xp 0 + rotMat g i' 1 * xp 1 + rotMat g i' 2 * xp 2
      - (rotMat g i' 0 * xq 0 + rotMat g i' 1 * xq 1 + rotMat g i' 2 * xq 2) ≤ s := by
    linarith [ap.2, aq.1]
  have := mul_le_mul_of_nonneg_left hle hD'.le
  linarith

/-! ## 3. 葉 N：近傍 -/

/-- 一次式の値 `Σₐ cₐ qₐ`。 -/
def linE (c : Fin 4 → ℤ) (q : Fin 4 → ℝ) : ℝ := c 0 * q 0 + c 1 * q 1 + c 2 * q 2 + c 3 * q 3

theorem linTerm_le {x : ℝ} {I : Iv} (hx : IvMem x I) (c : ℤ) : (linTerm c I : ℝ) ≤ c * x := by
  obtain ⟨h1, h2⟩ := hx
  unfold linTerm
  split_ifs with hc
  · push_cast
    exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hc)
  · push_cast
    exact mul_le_mul_of_nonpos_left h2 (by exact_mod_cast (not_le.1 hc).le)

theorem linLo_le {q : Fin 4 → ℝ} {B : Fin 4 → Iv} (hq : ∀ a, IvMem (q a) (B a)) (c : Fin 4 → ℤ) :
    (linLo B c : ℝ) ≤ linE c q := by
  unfold linLo linE
  push_cast
  linarith [linTerm_le (hq 0) (c 0), linTerm_le (hq 1) (c 1), linTerm_le (hq 2) (c 2),
    linTerm_le (hq 3) (c 3)]

theorem linE_lc (x y : ℤ) (r t : Fin 4 → ℤ) (q : Fin 4 → ℝ) :
    linE (lc x y r t) q = x * linE r q + y * linE t q := by
  simp only [linE, lc]; push_cast; ring

/-- 近傍の条件：`U = L q` で `U₀ > 0`、`i = 1, 2, 3` で `|rd Uᵢ| < rn U₀`。 -/
def NearR (rn rd : ℤ) (L : List ℤ) (q : Fin 4 → ℝ) : Prop :=
  0 < linE (nRow L 0) q ∧ ∀ i : Fin 3, |(rd : ℝ) * linE (nRow L (i.val + 1)) q| < rn * linE (nRow L 0) q

theorem near_pair {q : Fin 4 → ℝ} {B : Fin 4 → Iv} (hq : ∀ a, IvMem (q a) (B a)) {rn rd : ℤ}
    {r t : Fin 4 → ℤ} (h1 : decide (0 < linLo B (lc rn (-rd) r t)) = true)
    (h2 : decide (0 < linLo B (lc rn rd r t)) = true) :
    |(rd : ℝ) * linE t q| < rn * linE r q := by
  rw [decide_eq_true_eq] at h1 h2
  have a1 := linLo_le hq (lc rn (-rd) r t)
  have a2 := linLo_le hq (lc rn rd r t)
  rw [linE_lc] at a1 a2
  have b1 : (0 : ℝ) < linLo B (lc rn (-rd) r t) := by exact_mod_cast h1
  have b2 : (0 : ℝ) < linLo B (lc rn rd r t) := by exact_mod_cast h2
  push_cast at a1
  rw [abs_lt]
  constructor <;> linarith

/-- **葉 N の健全性。** -/
theorem leafN_sound (cfg : CfgW) {u : Fin 3 → ℝ} {b : UB} (hu : InB b u) {k : ℕ}
    (hok : leafOkW cfg b (.N k) = true) :
    NearR cfg.rn cfg.rd (cfg.nears.getD k []) (qv cfg.base.den u) := by
  simp only [leafOkW, nearOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨h0, a1⟩, b1⟩, a2⟩, b2⟩, a3⟩, b3⟩ := hok
  have hq := qv_mem (den := cfg.base.den) hu
  refine ⟨?_, fun i => ?_⟩
  · rw [decide_eq_true_eq] at h0
    have := linLo_le hq (nRow (cfg.nears.getD k []) 0)
    have h0' : (0 : ℝ) < linLo (qBox cfg.base.den b) (nRow (cfg.nears.getD k []) 0) := by
      exact_mod_cast h0
    linarith
  · fin_cases i
    · exact near_pair hq a1 b1
    · exact near_pair hq a2 b2
    · exact near_pair hq a3 b3

/-! ## 4. 組み立て -/

/-- **箱の木から面 0 へ（幅の葉・近傍の葉つき）。** 検査が受理され、点が駒の中、立方体の回転が `Gc` に入り、
近傍の葉の受け持ちでは面 0 が中心を内側に置く（`hnear`、近傍の定理）なら、回転の置き方で面 0（`x₀ < ρ`）が
中心を内側に置く。 -/
theorem side0_of_treeW {K : Set E3} {ρ s : ℝ} (hs : 0 ≤ s) (cfg : CfgW) (toks : List TokW)
    (hrun : runOkW cfg toks = true) (hden : 0 < cfg.base.den) (hD : 0 < cfg.base.D)
    (hc : (cfg.base.D : ℝ) * s / 2 ≤ cfg.base.c) (hh : (cfg.base.h : ℝ) ≤ cfg.base.D * ρ)
    (hpts : ∀ k, ∃ x ∈ K, ∀ j, (cfg.base.D : ℝ) * x j = ptOf cfg.base.pts k j)
    (hsyms : ∀ k, symM (cfg.base.syms.getD k idL) ∈ Gc)
    (hnear : ∀ (k : ℕ) (g : Motion) (u : Fin 3 → ℝ), IsProper g → g '' K ⊆ s • cube →
      Charts.ChartPt (rotMat g) cfg.base.den 0 u →
      NearR cfg.rn cfg.rd (cfg.nears.getD k []) (qv cfg.base.den u) → g.symm 0 0 < ρ) :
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
  obtain ⟨b, ⟨t, ht⟩, hub⟩ := runW_sound cfg toks hrun u huB
  cases t with
  | S a => simp [leafOkW] at ht
  | D k =>
    have h1 := leafD_sound cfg.base hu hub ht
    have h2 := hQmax _ (hsyms k)
    linarith
  | F e ix =>
    have h1 := leafF_sound_gen hs cfg.base hD hc hh hpts g1 hin1 hu hub ht
    rw [hsy] at h1
    linarith
  | W i p q =>
    exact leafW_sound hs cfg hD hc hpts g1 hin1 hu hub ht
  | N k =>
    have h1 := hnear k g1 u hg1 hin1 hu (leafN_sound cfg hub ht)
    rw [hsy] at h1
    linarith

end

end PackLean.NS5L
