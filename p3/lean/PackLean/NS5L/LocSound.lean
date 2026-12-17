import PackLean.NS5L.LocCore
import PackLean.NS5L.IvPolySound
import PackLean.Formal.BoxTree

/-!
# NS5L 段 5：近傍の箱の木の健全性（2026-12-05）

設計 `plan/NS5L_design.md` 18.3 節の部品 5（`LocSound`）。`runOkL` が受理されれば、根の箱のどの点
`v = (v₀, v₁, v₂, v₃)`（`D·v` が箱に入る）でも `LocGood`：幅の式のどれかが正、または（符号の式がどれも
決まった符号で、面の値の式のどれかが負）。式の実数の係数は `CoefRel C`（`C·係数 ∈ 区間`、`C > 0`）で結ぶ。
-/

namespace PackLean.NS5L

open PackLean.NS5L.Core
open PackLean.Formal

noncomputable section

/-- 点の性質：幅の式のどれかが正、または（符号がどれも決まった通りで、面の値の式のどれかが負）。 -/
def LocGood (ws : List (List (List ℕ × ℝ))) (as : List (Bool × List (List ℕ × ℝ)))
    (gs : List (List (List ℕ × ℝ))) (v : List ℝ) : Prop :=
  (∃ r ∈ ws, 0 < polyR v r) ∨
    ((∀ a ∈ as, if a.1 then 0 < polyR v a.2 else polyR v a.2 < 0) ∧ ∃ r ∈ gs, polyR v r < 0)

/-- 実数の係数と `LocCfg` の対応。 -/
structure LocRel (C : ℝ) (c : LocCfg) (ws : List (List (List ℕ × ℝ)))
    (as : List (Bool × List (List ℕ × ℝ))) (gs : List (List (List ℕ × ℝ))) : Prop where
  hw : List.Forall₂ (fun r p => CoefRel C r p.2) ws c.ws
  ha : List.Forall₂ (fun a p => a.1 = p.1 ∧ CoefRel C a.2 p.2.2) as c.as
  hg : List.Forall₂ (fun r p => CoefRel C r p.2) gs c.gs

/-- 箱に入る（長さ 4、`D·v` が端の間）。 -/
def InL (D : ℝ) (b : List ℤ × List ℤ) (v : Fin 4 → ℝ) : Prop :=
  b.1.length = 4 ∧ b.2.length = 4 ∧ BoxTree.InList 4 b.1 b.2 (fun j => D * v j)

/-- 点の並び。 -/
def vl (v : Fin 4 → ℝ) : List ℝ := [v 0, v 1, v 2, v 3]

theorem forall2_getD {α β : Type*} {R : α → β → Prop} {d1 : α} {d2 : β} (hd : R d1 d2) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ k, R (l1.getD k d1) (l2.getD k d2)
  | _, _, .nil, k => by simpa using hd
  | _, _, .cons h t, 0 => by simpa using h
  | _, _, .cons _ t, k + 1 => by simpa using forall2_getD hd t k

theorem getD_mem_or {α : Type*} (l : List α) (k : ℕ) (d : α) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => right; rfl
  | some a => left; exact List.mem_of_getElem? h

theorem len4 {l : List ℤ} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem boxMem_of_inL {D : ℝ} {b : List ℤ × List ℤ} {v : Fin 4 → ℝ} (h : InL D b v) :
    BoxMem D (vl v) (boxOf b.1 b.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a0, a1, a2, a3, ea⟩ := len4 h1
  obtain ⟨b0, b1, b2, b3, eb⟩ := len4 h2
  rw [ea, eb] at h3
  rw [ea, eb]
  have k0 := h3 0; have k1 := h3 1; have k2 := h3 2; have k3 := h3 3
  simp only [List.getD_cons_zero, List.getD_cons_succ] at k0 k1 k2 k3
  simp only [vl, boxOf, List.zipWith_cons_cons, List.zipWith_nil_right]
  exact .cons k0 (.cons k1 (.cons k2 (.cons k3 .nil)))

theorem pos_of_iv {C D P : ℝ} {J : Iv} (hC : 0 < C) (hD : 0 < D) {dm : ℕ} (h : IvMem (C * D ^ dm * P) J)
    (hj : (0 : ℤ) < J.lo) : 0 < P := by
  have a : (0 : ℝ) < J.lo := by exact_mod_cast hj
  have b := lt_of_lt_of_le a h.1
  have c : 0 < C * D ^ dm := mul_pos hC (pow_pos hD dm)
  exact (pos_iff_pos_of_mul_pos b).1 c

theorem neg_of_iv {C D P : ℝ} {J : Iv} (hC : 0 < C) (hD : 0 < D) {dm : ℕ} (h : IvMem (C * D ^ dm * P) J)
    (hj : J.hi < (0 : ℤ)) : P < 0 := by
  have a : (J.hi : ℝ) < 0 := by exact_mod_cast hj
  have b := lt_of_le_of_lt h.2 a
  have c : 0 < C * D ^ dm := mul_pos hC (pow_pos hD dm)
  by_contra hP
  push_neg at hP
  have := mul_nonneg c.le hP
  linarith

theorem signs_sound {C D : ℝ} {Dz : ℤ} (hD : (Dz : ℝ) = D) (hC : 0 < C) (hD0 : 0 < D) {xs : List ℝ}
    {B : List Iv} (hB : BoxMem D xs B) :
    ∀ {as : List (Bool × List (List ℕ × ℝ))} {ps : List (Bool × Nat × List (List Nat × Iv))},
      List.Forall₂ (fun a p => a.1 = p.1 ∧ CoefRel C a.2 p.2.2) as ps → ps.all (signOk B Dz) = true →
      ∀ a ∈ as, if a.1 then 0 < polyR xs a.2 else polyR xs a.2 < 0
  | _, _, .nil, _ => by simp
  | _, _, .cons (a := a) (b := p) h t, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨e, hr⟩ := h
      simp only [signOk, Bool.and_eq_true] at hall
      obtain ⟨⟨hdeg, hs⟩, _⟩ := hall
      have hm := polyIv_mem hD hB hr hdeg
      rw [e]
      split_ifs at hs ⊢ with hp
      · exact pos_of_iv hC hD0 hm (by simpa using hs)
      · exact neg_of_iv hC hD0 hm (by simpa using hs)
    · exact signs_sound hD hC hD0 hB t hall.2 x hx

theorem gs_sound {C D : ℝ} {Dz : ℤ} (hD : (Dz : ℝ) = D) (hC : 0 < C) (hD0 : 0 < D) {xs : List ℝ}
    {B : List Iv} (hB : BoxMem D xs B) :
    ∀ {gs : List (List (List ℕ × ℝ))} {ps : List (Nat × List (List Nat × Iv))},
      List.Forall₂ (fun r p => CoefRel C r p.2) gs ps → ps.any (gOk B Dz) = true →
      ∃ r ∈ gs, polyR xs r < 0
  | _, _, .nil, h => by simp at h
  | _, _, .cons (a := r) (b := p) h t, hany => by
    simp only [List.any_cons, Bool.or_eq_true] at hany
    rcases hany with h1 | h1
    · simp only [gOk, evalL, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨r, List.mem_cons_self .., neg_of_iv hC hD0 (polyIv_mem hD hB h h1.1) (of_decide_eq_true h1.2)⟩
    · obtain ⟨r', hr', hneg⟩ := gs_sound hD hC hD0 hB t h1
      exact ⟨r', List.mem_cons_of_mem _ hr', hneg⟩

/-- **葉の健全性。** -/
theorem leafL_sound {C D : ℝ} {c : LocCfg} (hD : (c.D : ℝ) = D) (hC : 0 < C) (hD0 : 0 < D)
    {ws : List (List (List ℕ × ℝ))} {as : List (Bool × List (List ℕ × ℝ))}
    {gs : List (List (List ℕ × ℝ))} (hr : LocRel C c ws as gs) {b : List ℤ × List ℤ} {t : LTok}
    (hok : leafOkL c b.1 b.2 t = true) {v : Fin 4 → ℝ} (hv : InL D b v) : LocGood ws as gs (vl v) := by
  have hB := boxMem_of_inL hv
  cases t with
  | S a => simp [leafOkL] at hok
  | W k =>
    simp only [leafOkL, evalL, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hrel := forall2_getD (R := fun (r : List (List ℕ × ℝ)) (p : ℕ × List (List ℕ × Iv)) =>
      CoefRel C r p.2) (d1 := []) (d2 := ((0 : ℕ), ([] : List (List ℕ × Iv))))
      (show CoefRel C [] [] from List.Forall₂.nil) hr.hw k
    have hm := polyIv_mem hD hB hrel hok.1
    have hp := pos_of_iv hC hD0 hm (of_decide_eq_true hok.2)
    left
    rcases getD_mem_or ws k [] with h | h
    · exact ⟨_, h, hp⟩
    · rw [h] at hp; simp [polyR] at hp
  | F =>
    simp only [leafOkL, Bool.and_eq_true] at hok
    right
    exact ⟨signs_sound hD hC hD0 hB hr.ha hok.1, gs_sound hD hC hD0 hB hr.hg hok.2⟩

/-! ## 木の歩み -/

theorem inL_split {D : ℝ} {b : List ℤ × List ℤ} (a : ℕ) (m : ℤ) {v : Fin 4 → ℝ} (h : InL D b v) :
    InL D (b.1, b.2.set a m) v ∨ InL D (b.1.set a m, b.2) v := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases BoxTree.set_cover a m h3 with h | h
  · exact Or.inl ⟨h1, by simpa using h2, h⟩
  · exact Or.inr ⟨by simpa using h1, h2, h⟩

theorem stepL_nil (c : LocCfg) (s : LSt) (t : LTok) (h : s.stack = []) :
    stepL c s t = ⟨[], false⟩ := by
  unfold stepL; rw [h]

theorem stepL_S (c : LocCfg) (s : LSt) {b : List ℤ × List ℤ} {rest : List (List ℤ × List ℤ)}
    (h : s.stack = b :: rest) (a : ℕ) :
    stepL c s (.S a) = ⟨(b.1, b.2.set a ((b.1.getD a 0 + b.2.getD a 0) / 2)) ::
      (b.1.set a ((b.1.getD a 0 + b.2.getD a 0) / 2), b.2) :: rest, s.ok⟩ := by
  unfold stepL; rw [h]

theorem stepL_leaf (c : LocCfg) (s : LSt) {b : List ℤ × List ℤ} {rest : List (List ℤ × List ℤ)}
    (h : s.stack = b :: rest) (t : LTok) (ht : ∀ a, t ≠ .S a) :
    stepL c s t = ⟨rest, s.ok && leafOkL c b.1 b.2 t⟩ := by
  unfold stepL; rw [h]
  cases t with
  | S a => exact absurd rfl (ht a)
  | _ => rfl

theorem stepL_alive (c : LocCfg) (s : LSt) (t : LTok) (h : (stepL c s t).ok = true) : s.ok = true := by
  rcases hs : s.stack with _ | ⟨b, rest⟩
  · rw [stepL_nil c s t hs] at h; exact absurd h (by decide)
  · cases t with
    | S a => rw [stepL_S c s hs] at h; exact h
    | W k => rw [stepL_leaf c s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1
    | F => rw [stepL_leaf c s hs _ (by intro a h; cases h), Bool.and_eq_true] at h; exact h.1

theorem stepL_spec (c : LocCfg) (D : ℝ) :
    BoxTree.StepSpec (stepL c) LSt.stack (fun s => s.ok = true) (InL D)
      (fun b => ∃ t, leafOkL c b.1 b.2 t = true) := by
  intro s t b rest hs ha
  by_cases hS : ∃ a, t = .S a
  · obtain ⟨a, rfl⟩ := hS
    rw [stepL_S c s hs]
    dsimp only
    exact BoxTree.spec_split2 (rest := rest) (Good := fun b => ∃ t, leafOkL c b.1 b.2 t = true) rfl
      (fun v hv => inL_split a _ hv)
  · push_neg at hS
    rw [stepL_leaf c s hs t hS] at ha ⊢
    rw [Bool.and_eq_true] at ha
    dsimp only
    exact BoxTree.spec_leaf (rest := rest) (In := InL D)
      (Good := fun b => ∃ t, leafOkL c b.1 b.2 t = true) rfl ⟨t, ha.2⟩

/-- **木の健全性。** 検査が受理されれば、根の箱のどの点でも `LocGood`。 -/
theorem runL_sound {C D : ℝ} {c : LocCfg} (hD : (c.D : ℝ) = D) (hC : 0 < C) (hD0 : 0 < D)
    {ws : List (List (List ℕ × ℝ))} {as : List (Bool × List (List ℕ × ℝ))}
    {gs : List (List (List ℕ × ℝ))} (hr : LocRel C c ws as gs)
    (roots : List (List ℤ × List ℤ)) (toks : List LTok) (hrun : runOkL c roots toks = true)
    (v : Fin 4 → ℝ) (hv : ∃ b ∈ roots, InL D b v) : LocGood ws as gs (vl v) := by
  simp only [runOkL, Bool.and_eq_true, List.isEmpty_iff] at hrun
  obtain ⟨b, ⟨t, ht⟩, hb⟩ := BoxTree.run_cover (stepL c) LSt.stack (fun s => s.ok = true) (InL D) _
    (fun s t => stepL_alive c s t) (stepL_spec c D) toks ⟨roots, true⟩ hrun.1 hrun.2 v hv
  exact leafL_sound hD hC hD0 hr ht hb

end

end PackLean.NS5L
