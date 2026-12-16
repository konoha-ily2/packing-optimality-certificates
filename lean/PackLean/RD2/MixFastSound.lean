import PackLean.RD2.MixFast

/-!
# RD2h (2026-11-29): soundness of the fast mixed lower bound

Written by hand (Claude, Opus 5.5). Design: `plan/RD2_leaf_rules.md` §18.

Part 1: the values of the dense list version (`MixFast.fastPoly`): the same value as `mixPoly`
(`TetMixBox.mixPoly_eval`), so the rule of `mixLb` on it is sound.
-/

namespace PackLean.RD2.MixFastSound

open PackLean.D28 (FE fadd fsmul fofInt fzero Mono Poly loHi monoLb Prob NBox RBox rboxQ rotQ Quad
  nth vecGet qsmul)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.QuadSem
open PackLean.Formal.PolySem5 (pEval5 WF5 m5 m5_five)
open PackLean.RD2.MixFast

/-! ## 1. Lists of field elements -/

/-- `n` entries, each with the length invariant. -/
def LV (ps : List ℕ) (n : ℕ) (c : List FE) : Prop := c.length = n ∧ ∀ a ∈ c, Len ps a

variable {ps : List ℕ}

theorem lv_vadd {n : ℕ} {a b : List FE} (ha : LV ps n a) (hb : LV ps n b) : LV ps n (vadd a b) := by
  refine ⟨by simp [vadd, ha.1, hb.1], ?_⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  simp only [vadd, List.getElem_zipWith]
  exact len_fadd (ha.2 _ (List.getElem_mem _)) (hb.2 _ (List.getElem_mem _))

theorem zw_vadd : ∀ (a b : List FE) (m : List ℝ), a.length = b.length → (∀ c ∈ a, Len ps c) →
    (∀ c ∈ b, Len ps c) →
    (List.zipWith (fun (c : FE) (y : ℝ) => fval ps c * y) (vadd a b) m).sum
      = (List.zipWith (fun (c : FE) (y : ℝ) => fval ps c * y) a m).sum
        + (List.zipWith (fun (c : FE) (y : ℝ) => fval ps c * y) b m).sum
  | [], [], m, _, _, _ => by simp [vadd]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _ => by simp [vadd]
  | x :: a, y :: b, z :: m, h, ha, hb => by
    have ih := zw_vadd a b m (by simpa using h) (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    simp only [vadd, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, fval_fadd (ha x List.mem_cons_self) (hb y List.mem_cons_self)]
    ring

theorem gEval_vadd {a b : List FE} (ha : LV ps 10 a) (hb : LV ps 10 b) (s : Fin 3 → ℝ) :
    gEval ps (vadd a b) s = gEval ps a s + gEval ps b s :=
  zw_vadd a b _ (ha.1.trans hb.1.symm) ha.2 hb.2

theorem lv_qF {c : FE} (hc : Len ps c) (q : Quad) : LV ps q.length (qF c q) := by
  refine ⟨by simp [qF], ?_⟩
  intro a ha
  simp only [qF, List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  exact len_fsmul r hc

theorem zw_qF (c : FE) : ∀ (q : Quad) (m : List ℝ),
    (List.zipWith (fun (a : FE) (y : ℝ) => fval ps a * y) (qF c q) m).sum
      = fval ps c * (List.zipWith (fun (d : ℤ) (y : ℝ) => (d : ℝ) * y) q m).sum
  | [], m => by simp [qF]
  | _ :: _, [] => by simp [qF]
  | r :: q, y :: m => by
    have ih := zw_qF c q m
    simp only [qF, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, fval_fsmul]
    ring

theorem gEval_qF (c : FE) (q : Quad) (s : Fin 3 → ℝ) : gEval ps (qF c q) s = fval ps c * qEval q s :=
  zw_qF c q (qmono s)

/-! ## 2. The `T k e` -/

theorem T_fold (k e : ℕ) (s : Fin 3 → ℝ) : ∀ (prs : List (List FE × (Quad × Quad × Quad))) (acc : List FE),
    LV ps 10 acc → (∀ p ∈ prs, Len ps (nth p.1 k []) ∧ (sel e p.2).length = 10) →
    LV ps 10 (prs.foldl (fun acc p => vadd acc (qF (nth p.1 k []) (sel e p.2))) acc) ∧
    gEval ps (prs.foldl (fun acc p => vadd acc (qF (nth p.1 k []) (sel e p.2))) acc) s
      = gEval ps acc s + (prs.map fun p => fval ps (nth p.1 k []) * qEval (sel e p.2) s).sum
  | [], acc, h, _ => by simp [h]
  | p :: prs, acc, h, hp => by
    have h1 := hp p List.mem_cons_self
    have hq : LV ps 10 (qF (nth p.1 k []) (sel e p.2)) := by
      have := lv_qF h1.1 (sel e p.2); rwa [h1.2] at this
    have ih := T_fold k e s prs _ (lv_vadd h hq) (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨ih.1, ?_⟩
    rw [ih.2, gEval_vadd h hq, gEval_qF]
    ring

/-! ## 3. The blocks -/

open PackLean.RD2.TetMixBox (sR sN)

theorem sR0 (x : Fin 5 → ℝ) : sR x 0 = x 2 := rfl
theorem sR1 (x : Fin 5 → ℝ) : sR x 1 = x 3 := rfl
theorem sR2 (x : Fin 5 → ℝ) : sR x 2 = x 4 := rfl

theorem lv10 {c : List FE} (h : LV ps 10 c) : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9,
    c = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] ∧ Len ps c0 ∧ Len ps c1 ∧ Len ps c2 ∧ Len ps c3 ∧
    Len ps c4 ∧ Len ps c5 ∧ Len ps c6 ∧ Len ps c7 ∧ Len ps c8 ∧ Len ps c9 := by
  obtain ⟨hl, hc⟩ := h
  match c, hl with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2⟩

theorem blk_cub (a b : ℕ) {c u1 u2 u3 : List FE} (hc : LV ps 10 c) (h1 : LV ps 10 u1)
    (h2 : LV ps 10 u2) (h3 : LV ps 10 u3) (x : Fin 5 → ℝ) :
    WF5 ps (blk [a, b] (cubS c u1 u2 u3)) ∧
    pEval5 ps (blk [a, b] (cubS c u1 u2 u3)) x = x 0 ^ a * x 1 ^ b *
      (gEval ps c (sR x) + x 2 * gEval ps u1 (sR x) + x 3 * gEval ps u2 (sR x) + x 4 * gEval ps u3 (sR x)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := lv10 hc
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := lv10 h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := lv10 h2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rfl, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := lv10 h3
  constructor
  · intro e he
    simp only [blk, cubS, cmon, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by simp only [len_fadd, *]⟩
  · simp only [blk, cubS, cmon, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      pEval5, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append, m5_five, gEval, qmono,
      List.zipWith_cons_cons, List.zipWith_nil_left, fval_fadd, len_fadd, *]
    simp only [sR0, sR1, sR2]
    ring

theorem blk_quad (a b : ℕ) {c : List FE} (hc : LV ps 10 c) (x : Fin 5 → ℝ) :
    WF5 ps (blk [a, b] c) ∧ pEval5 ps (blk [a, b] c) x = x 0 ^ a * x 1 ^ b * gEval ps c (sR x) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := lv10 hc
  constructor
  · intro e he
    simp only [blk, cmon, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by assumption⟩
  · simp only [blk, cmon, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.zip_nil_left, pEval5, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append,
      m5_five, gEval, qmono, List.zipWith_cons_cons, List.zipWith_nil_left]
    simp only [sR0, sR1, sR2]
    ring

theorem wf_append {p q : Poly} (hp : WF5 ps p) (hq : WF5 ps q) : WF5 ps (p ++ q) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact hp e h
  · exact hq e h

theorem pEval5_append (p q : Poly) (x : Fin 5 → ℝ) : pEval5 ps (p ++ q) x = pEval5 ps p x + pEval5 ps q x := by
  simp [pEval5]

/-! ## 4. The dense polynomial in terms of the `T k e` -/

section Dense

open PackLean.Formal.TetFar (WF)

variable (P : Prob) (nb : NBox) (rb : RBox) (qa : ℕ) (sl : List (List (ℕ × List ℤ)))

/-- The value of `T k e` at the `R` part of `x`. -/
noncomputable def gT (x : Fin 5 → ℝ) (k e : ℕ) : ℝ := gEval P.ps (T P nb rb qa sl k e) (sR x)

theorem fast_eval (hT : ∀ k < 6, ∀ e < 3, LV P.ps 10 (T P nb rb qa sl k e)) (x : Fin 5 → ℝ) :
    WF5 P.ps (fastPoly P nb rb qa sl) ∧ pEval5 P.ps (fastPoly P nb rb qa sl) x =
      (gT P nb rb qa sl x 0 0 + x 2 * gT P nb rb qa sl x 3 0 + x 3 * gT P nb rb qa sl x 4 0
        + x 4 * gT P nb rb qa sl x 5 0)
      + x 0 * ((gT P nb rb qa sl x 0 1 + gT P nb rb qa sl x 1 0) + x 2 * gT P nb rb qa sl x 3 1
        + x 3 * gT P nb rb qa sl x 4 1 + x 4 * gT P nb rb qa sl x 5 1)
      + x 1 * ((gT P nb rb qa sl x 0 2 + gT P nb rb qa sl x 2 0) + x 2 * gT P nb rb qa sl x 3 2
        + x 3 * gT P nb rb qa sl x 4 2 + x 4 * gT P nb rb qa sl x 5 2)
      + x 0 ^ 2 * gT P nb rb qa sl x 1 1 + x 0 * x 1 * (gT P nb rb qa sl x 1 2 + gT P nb rb qa sl x 2 1)
      + x 1 ^ 2 * gT P nb rb qa sl x 2 2 := by
  have h00 := hT 0 (by norm_num) 0 (by norm_num)
  have h01 := hT 0 (by norm_num) 1 (by norm_num)
  have h02 := hT 0 (by norm_num) 2 (by norm_num)
  have h10 := hT 1 (by norm_num) 0 (by norm_num)
  have h11 := hT 1 (by norm_num) 1 (by norm_num)
  have h12 := hT 1 (by norm_num) 2 (by norm_num)
  have h20 := hT 2 (by norm_num) 0 (by norm_num)
  have h21 := hT 2 (by norm_num) 1 (by norm_num)
  have h22 := hT 2 (by norm_num) 2 (by norm_num)
  have h30 := hT 3 (by norm_num) 0 (by norm_num)
  have h31 := hT 3 (by norm_num) 1 (by norm_num)
  have h32 := hT 3 (by norm_num) 2 (by norm_num)
  have h40 := hT 4 (by norm_num) 0 (by norm_num)
  have h41 := hT 4 (by norm_num) 1 (by norm_num)
  have h42 := hT 4 (by norm_num) 2 (by norm_num)
  have h50 := hT 5 (by norm_num) 0 (by norm_num)
  have h51 := hT 5 (by norm_num) 1 (by norm_num)
  have h52 := hT 5 (by norm_num) 2 (by norm_num)
  have b1 := blk_cub 0 0 h00 h30 h40 h50 x
  have b2 := blk_cub 1 0 (lv_vadd h01 h10) h31 h41 h51 x
  have b3 := blk_cub 0 1 (lv_vadd h02 h20) h32 h42 h52 x
  have b4 := blk_quad 2 0 h11 x
  have b5 := blk_quad 1 1 (lv_vadd h12 h21) x
  have b6 := blk_quad 0 2 h22 x
  refine ⟨?_, ?_⟩
  · simp only [fastPoly]
    exact wf_append (wf_append (wf_append (wf_append (wf_append b1.1 b2.1) b3.1) b4.1) b5.1) b6.1
  · simp only [fastPoly]
    rw [pEval5_append, pEval5_append, pEval5_append, pEval5_append, pEval5_append, b1.2, b2.2, b3.2,
      b4.2, b5.2, b6.2, gEval_vadd h01 h10, gEval_vadd h02 h20, gEval_vadd h12 h21]
    simp only [gT]
    ring

/-- `W` at `x`: `W₀ + x₀ W₁ + … + x₄ W₅`. -/
noncomputable def Wv (w : List FE) (x : Fin 5 → ℝ) : ℝ :=
  fval P.ps (nth w 0 []) + x 0 * fval P.ps (nth w 1 []) + x 1 * fval P.ps (nth w 2 [])
    + x 2 * fval P.ps (nth w 3 []) + x 3 * fval P.ps (nth w 4 []) + x 4 * fval P.ps (nth w 5 [])

/-- `M` at `x`: `Q₁ + x₀ Q_{x₀} + x₁ Q_{x₁}`. -/
noncomputable def Mv (m : Quad × Quad × Quad) (x : Fin 5 → ℝ) : ℝ :=
  qEval m.1 (sR x) + x 0 * qEval m.2.1 (sR x) + x 1 * qEval m.2.2 (sR x)

/-- The pairs satisfy the length invariants. -/
def PairsOk (prs : List (List FE × (Quad × Quad × Quad))) : Prop :=
  ∀ p ∈ prs, (∀ k < 6, Len P.ps (nth p.1 k [])) ∧ p.2.1.length = 10 ∧ p.2.2.1.length = 10 ∧
    p.2.2.2.length = 10

theorem T_val (hp : PairsOk P (pairs P nb rb sl)) (hG : ∀ e < 3, Len P.ps (G P nb e))
    (hN : (Nq P rb qa).length = 10) (hz : Len P.ps (fzero P.nb)) (x : Fin 5 → ℝ) :
    ∀ k < 6, ∀ e < 3, LV P.ps 10 (T P nb rb qa sl k e) ∧ gT P nb rb qa sl x k e
      = (if k = 0 then fval P.ps (G P nb e) * qEval (Nq P rb qa) (sR x) else 0)
        + ((pairs P nb rb sl).map fun p => fval P.ps (nth p.1 k []) * qEval (sel e p.2) (sR x)).sum := by
  intro k hk e he
  have hp' : ∀ p ∈ pairs P nb rb sl, Len P.ps (nth p.1 k []) ∧ (sel e p.2).length = 10 := by
    intro p hpm
    obtain ⟨h1, h2, h3, h4⟩ := hp p hpm
    refine ⟨h1 k hk, ?_⟩
    interval_cases e <;> assumption
  have h0 : LV P.ps 10 (if k = 0 then qF (G P nb e) (Nq P rb qa) else List.replicate 10 (fzero P.nb)) := by
    split_ifs
    · have := lv_qF (hG e he) (Nq P rb qa); rwa [hN] at this
    · exact ⟨by simp, fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hz⟩
  have := T_fold k e (sR x) (pairs P nb rb sl) _ h0 hp'
  refine ⟨this.1, ?_⟩
  simp only [gT, T]
  rw [this.2]
  congr 1
  split_ifs
  · exact gEval_qF _ _ _
  · simp [gEval, qmono, List.replicate, fval_fzero]

end Dense

/-! ## 5. Regrouping by pairs; the values of `W` and `M` -/

section Pairs

variable (P : Prob)

theorem regroup (x : Fin 5 → ℝ) (prs : List (List FE × (Quad × Quad × Quad))) :
    let S := fun k e => (prs.map fun p => fval P.ps (nth p.1 k []) * qEval (sel e p.2) (sR x)).sum
    (S 0 0 + x 2 * S 3 0 + x 3 * S 4 0 + x 4 * S 5 0) + x 0 * ((S 0 1 + S 1 0) + x 2 * S 3 1 + x 3 * S 4 1 + x 4 * S 5 1) + x 1 * ((S 0 2 + S 2 0) + x 2 * S 3 2 + x 3 * S 4 2 + x 4 * S 5 2) + x 0 ^ 2 * S 1 1 + x 0 * x 1 * (S 1 2 + S 2 1) + x 1 ^ 2 * S 2 2 = (prs.map fun p => Wv P p.1 x * Mv p.2 x).sum := by
  induction prs with
  | nil => simp
  | cons p prs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    simp only [Wv, Mv, sel]
    ring

theorem fold_W (f : (ℕ × List ℤ) → FE) (a : (ℕ × List ℤ) → ℤ) (hf : ∀ t, Len P.ps (f t)) :
    ∀ (l : List (ℕ × List ℤ)) (acc : FE), Len P.ps acc →
      Len P.ps (l.foldl (fun acc t => fadd acc (fsmul (a t) (f t))) acc) ∧
      fval P.ps (l.foldl (fun acc t => fadd acc (fsmul (a t) (f t))) acc)
        = fval P.ps acc + (l.map fun t => (a t : ℝ) * fval P.ps (f t)).sum
  | [], acc, h => by simp [h]
  | t :: l, acc, h => by
    have h1 : Len P.ps (fadd acc (fsmul (a t) (f t))) := len_fadd h (len_fsmul _ (hf t))
    have ih := fold_W f a hf l _ h1
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨ih.1, ?_⟩
    rw [ih.2, fval_fadd h (len_fsmul _ (hf t)), fval_fsmul]
    ring

theorem nth_Wj (s1 : List (ℕ × List ℤ)) (j k : ℕ) (hk : k < 6) :
    nth (Wj P s1 j) k [] = s1.foldl (fun acc t =>
      fadd acc (fsmul (t.2.getD k 0) (vecGet (nth P.verts t.1 []) j P.nb))) (fzero P.nb) := by
  simp [Wj, nth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]

variable (hv : ∀ t : ℕ × List ℤ, ∀ j, Len P.ps (vecGet (nth P.verts t.1 []) j P.nb))
  (hz : Len P.ps (fzero P.nb))
include hv hz

theorem len_Wj (s1 : List (ℕ × List ℤ)) (j : ℕ) : ∀ k < 6, Len P.ps (nth (Wj P s1 j) k []) := by
  intro k hk
  rw [nth_Wj P s1 j k hk]
  exact (fold_W P _ _ (fun t => hv t j) s1 _ hz).1

theorem Wv_Wj (s1 : List (ℕ × List ℤ)) (j : ℕ) (x : Fin 5 → ℝ) :
    Wv P (Wj P s1 j) x
      = (s1.map fun t => TetMix.lin 5 t.2 (sN x) * fval P.ps (vecGet (nth P.verts t.1 []) j P.nb)).sum := by
  have e : ∀ k < 6, fval P.ps (nth (Wj P s1 j) k [])
      = (s1.map fun t => ((t.2.getD k 0 : ℤ) : ℝ) * fval P.ps (vecGet (nth P.verts t.1 []) j P.nb)).sum := by
    intro k hk
    rw [nth_Wj P s1 j k hk, (fold_W P _ (fun t => t.2.getD k 0) (fun t => hv t j) s1 _ hz).2,
      fval_fzero, zero_add]
  simp only [Wv]
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num),
    e 5 (by norm_num)]
  clear e
  induction s1 with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    simp only [TetMix.lin, Finset.sum_range_succ, Finset.sum_range_zero, sN]
    ring

end Pairs

theorem zw3 (a b c : ℤ) : ∀ (q1 q2 q3 : List ℤ) (m : List ℝ), q1.length = q2.length →
    q2.length = q3.length →
    (List.zipWith (fun (d : ℤ) (y : ℝ) => (d : ℝ) * y)
      (List.zipWith3 (fun x y z => a * x + b * y + c * z) q1 q2 q3) m).sum
      = a * (List.zipWith (fun (d : ℤ) (y : ℝ) => (d : ℝ) * y) q1 m).sum
        + b * (List.zipWith (fun (d : ℤ) (y : ℝ) => (d : ℝ) * y) q2 m).sum
        + c * (List.zipWith (fun (d : ℤ) (y : ℝ) => (d : ℝ) * y) q3 m).sum
  | [], [], [], m, _, _ => by simp
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h
  | [], [], _ :: _, _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _ => by simp
  | x :: q1, y :: q2, z :: q3, w :: m, h1, h2 => by
    have ih := zw3 a b c q1 q2 q3 m (by simpa using h1) (by simpa using h2)
    simp only [List.zipWith3, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem qEval_qlin (a b c : ℤ) {q1 q2 q3 : Quad} (h1 : q1.length = q2.length) (h2 : q2.length = q3.length)
    (s : Fin 3 → ℝ) : qEval (qlin a b c q1 q2 q3) s = a * qEval q1 s + b * qEval q2 s + c * qEval q3 s :=
  zw3 a b c q1 q2 q3 (qmono s) h1 h2

theorem len_zw3 (f : ℤ → ℤ → ℤ → ℤ) : ∀ (q1 q2 q3 : List ℤ),
    (List.zipWith3 f q1 q2 q3).length = min q1.length (min q2.length q3.length)
  | [], _, _ => by simp [List.zipWith3]
  | _ :: _, [], _ => by simp [List.zipWith3]
  | _ :: _, _ :: _, [] => by simp [List.zipWith3]
  | _ :: a, _ :: b, _ :: c => by
    simp only [List.zipWith3, List.length_cons, len_zw3 f a b c]
    omega

theorem qlin_length (a b c : ℤ) (q1 q2 q3 : Quad) :
    (qlin a b c q1 q2 q3).length = min q1.length (min q2.length q3.length) := len_zw3 _ q1 q2 q3

theorem sum3 {α : Type*} (l : List α) (g : α → ℝ) (f : α → ℕ → ℝ) (m0 m1 m2 : ℝ) :
    (l.map fun t => g t * f t 0).sum * m0 + (l.map fun t => g t * f t 1).sum * m1
      + (l.map fun t => g t * f t 2).sum * m2
      = (l.map fun t => g t * (f t 0 * m0 + f t 1 * m1 + f t 2 * m2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-! ## 6. The identity: the dense polynomial has the value of `mixPoly` -/

section Main

open PackLean.Formal.TetFar (WF VV c0r betar nx ny)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.Polytope (dot)
open PackLean.RD2.TetMixBox (nval pdir bI faceSlots form_val nval_dot sum_lin_wsum wsum_cmul)
open PackLean.RD2.TetMix (dualMix slotW wsum lin)
open PackLean.Formal.PolyLP (M3 mv)

variable {P : Prob} {nb : NBox} {rb : RBox} (hwf : WF P) {x : Fin 5 → ℝ} {R : M3} {Nv : ℝ}
  (hR : ∀ i j : Fin 3, qEval (nth (rotQ (rboxQ P.rden rb)).1 (3 * i.val + j.val) []) (sR x) = Nv * R i j)
  (hN : qEval (rotQ (rboxQ P.rden rb)).2 (sR x) = Nv)

include hwf

theorem rq_len (i j : ℕ) (h : 3 * i + j < 9) : (rq P rb i j).length = 10 :=
  PackLean.Formal.TetFar.mem_rq (P := P) h

theorem hz : Len P.ps (fzero P.nb) := by rw [hwf.nb]; exact len_fzero P.ps

theorem hv : ∀ t : ℕ × List ℤ, ∀ j, Len P.ps (vecGet (nth P.verts t.1 []) j P.nb) :=
  fun t j => PackLean.Formal.FarAccept.len_get hwf.nb hwf.verts t.1 j

theorem pairsOk (sl : List (List (ℕ × List ℤ))) : PairsOk P (pairs P nb rb sl) := by
  have hl : ∀ i j, 3 * i + j < 9 → (rq P rb i j).length = 10 := fun i j h => rq_len hwf i j h
  intro p hp
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;>
  · refine ⟨len_Wj P (hv hwf) (hz hwf) _ j, ?_⟩
    simp only [Mn, Mf, qlin_length, D28.qsmul, List.length_map]
    rw [hl 0 j (by omega), hl 1 j (by omega), hl 2 j (by omega)]
    simp

theorem lenG : ∀ e < 3, Len P.ps (G P nb e) := by
  intro e he
  have h1 := hwf.c0; have h2 := hwf.beta
  have hf : Len P.ps (fofInt P.nb ((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden)) := by
    rw [hwf.nb]; exact len_fofInt _ _
  interval_cases e <;> simp only [G] <;>
    first
    | exact len_fadd (len_fadd (len_fsmul _ h1) hf) (len_fsmul _ h2)
    | exact len_fsmul _ h1
    | exact len_fadd (len_fsmul _ h1) (len_fsmul _ h2)

theorem lenN (qa : ℕ) : (Nq P rb qa).length = 10 := by
  obtain ⟨wq, xq, yq, zq, hq⟩ := QuadSem.rboxQ_four P.rden rb
  obtain ⟨_, _, hlN⟩ := QuadSem.rotQ_length wq xq yq zq
  simp only [Nq, D28.qsmul, List.length_map]
  rw [hq]; exact hlN

/-- The constant part. -/
theorem G_val (qa : ℕ) (hnd : (P.nden : ℝ) ≠ 0) :
    (fval P.ps (G P nb 0) + x 0 * fval P.ps (G P nb 1) + x 1 * fval P.ps (G P nb 2))
      * qEval (Nq P rb qa) (sR x)
      = ((-(4 * (qa : ℤ) * P.dv) : ℤ) : ℝ) * ((fval P.ps P.c0.num * ((((P.beta.den : ℤ) * nb.kden : ℤ) : ℝ)
          * (P.nden * dot (pdir P nb x) (bT 2))) + (((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden : ℤ) : ℝ)
          + fval P.ps P.beta.num * ((((P.c0.den : ℤ) * nb.kden : ℤ) : ℝ) * nval P nb x 1))
          * qEval (rotQ (rboxQ P.rden rb)).2 (sR x)) := by
  have h1 := hwf.c0; have h2 := hwf.beta
  have hf : Len P.ps (fofInt P.nb ((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden)) := by
    rw [hwf.nb]; exact len_fofInt _ _
  have hfv : fval P.ps (fofInt P.nb ((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden))
      = (((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden : ℤ) : ℝ) := by
    rw [hwf.nb]; exact fval_fofInt _ _
  have e2 := nval_dot nb x 2 hnd
  simp only [bI, nth, show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ] at e2
  simp only [G, Nq, qEval_qsmul, fval_fadd (len_fadd (len_fsmul _ h1) hf) (len_fsmul _ h2),
    fval_fadd (len_fsmul _ h1) hf, fval_fadd (len_fsmul _ h1) (len_fsmul _ h2), fval_fsmul, hfv]
  rw [← e2]
  simp only [nval, PackLean.Formal.TetFar.nx, PackLean.Formal.TetFar.ny, cx, cy, wx, wy]
  push_cast
  ring

include hR in
/-- The slot of `n`. -/
theorem slotN_val (hnd : (P.nden : ℝ) ≠ 0) (s1 : List (ℕ × List ℤ)) :
    Wv P (Wj P s1 0) x * Mv (Mn P nb rb 0) x + Wv P (Wj P s1 1) x * Mv (Mn P nb rb 1) x
      + Wv P (Wj P s1 2) x * Mv (Mn P nb rb 2) x
      = ((4 * LL P nb : ℤ) : ℝ) * (s1.map fun t => lin 5 t.2 (sN x) *
          (P.nden * P.dv * Nv * dot (pdir P nb x) (mv R (VV P t.1)))).sum := by
  have hl : ∀ i j, 3 * i + j < 9 → (rq P rb i j).length = 10 := fun i j h => rq_len hwf i j h
  have hM : ∀ j < 3, Mv (Mn P nb rb j) x = ((4 * LL P nb : ℤ) : ℝ) *
      (nval P nb x 0 * qEval (rq P rb 0 j) (sR x) + nval P nb x 1 * qEval (rq P rb 1 j) (sR x)
        + nval P nb x 2 * qEval (rq P rb 2 j) (sR x)) := by
    intro j hj
    simp only [Mv, Mn, qEval_qsmul]
    rw [qEval_qlin _ _ _ ((hl 0 j (by omega)).trans (hl 1 j (by omega)).symm)
      ((hl 1 j (by omega)).trans (hl 2 j (by omega)).symm)]
    simp only [nval, PackLean.Formal.TetFar.nx, PackLean.Formal.TetFar.ny, cx, cy, wx, wy]
    push_cast
    ring
  rw [Wv_Wj P (hv hwf) (hz hwf), Wv_Wj P (hv hwf) (hz hwf), Wv_Wj P (hv hwf) (hz hwf),
    hM 0 (by norm_num), hM 1 (by norm_num), hM 2 (by norm_num),
    sum3 s1 (fun t => lin 5 t.2 (sN x)) (fun t j => fval P.ps (vecGet (nth P.verts t.1 []) j P.nb)),
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  have hf := form_val rb hwf x hR (nval P nb x) t.1
  simp only [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.reduceDiv, Nat.reduceMod] at hf
  have : (!₂[nval P nb x 0, nval P nb x 1, nval P nb x 2] : PackLean.Formal.E3) = (P.nden : ℝ) • pdir P nb x := by
    ext i; fin_cases i <;> simp [nval, pdir] <;> field_simp
  rw [this] at hf
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hf ⊢
  simp only [rq, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  linear_combination (((4 * LL P nb : ℤ) : ℝ) * lin 5 t.2 (sN x)) * hf

include hR in
/-- The slot of the face `f`. -/
theorem slotF_val (hnd : (P.nden : ℝ) ≠ 0) (f : Fin 4) (s1 : List (ℕ × List ℤ)) :
    Wv P (Wj P s1 0) x * Mv (Mf P nb rb f.val 0) x + Wv P (Wj P s1 1) x * Mv (Mf P nb rb f.val 1) x
      + Wv P (Wj P s1 2) x * Mv (Mf P nb rb f.val 2) x
      = ((LL P nb : ℤ) : ℝ) * (s1.map fun t => lin 5 t.2 (sN x) *
          (P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT f))
            * (P.dv * Nv * dot (bT f) (mv R (VV P t.1))))).sum := by
  have hl : ∀ i j, 3 * i + j < 9 → (rq P rb i j).length = 10 := fun i j h => rq_len hwf i j h
  have e2 := nval_dot nb x 2 hnd
  have ef := nval_dot nb x f hnd
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.val_two] at e2 ef
  have hw : ((bI 2 0 - bI f.val 0) * cx nb + (bI 2 1 - bI f.val 1) * cy nb + (bI 2 2 - bI f.val 2) * P.nden : ℤ)
      + ((bI 2 0 - bI f.val 0) * wx nb : ℤ) * x 0 + ((bI 2 1 - bI f.val 1) * wy nb : ℤ) * x 1
      = P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT f)) := by
    rw [mul_sub, ← e2, ← ef]
    simp only [nval, PackLean.Formal.TetFar.nx, PackLean.Formal.TetFar.ny, cx, cy, wx, wy]
    push_cast
    ring
  have hM : ∀ j < 3, Mv (Mf P nb rb f.val j) x = ((LL P nb : ℤ) : ℝ) *
      (P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT f))) *
      ((bI f.val 0 : ℝ) * qEval (rq P rb 0 j) (sR x) + (bI f.val 1 : ℝ) * qEval (rq P rb 1 j) (sR x)
        + (bI f.val 2 : ℝ) * qEval (rq P rb 2 j) (sR x)) := by
    intro j hj
    simp only [Mv, Mf, qEval_qsmul]
    rw [qEval_qlin _ _ _ ((hl 0 j (by omega)).trans (hl 1 j (by omega)).symm)
      ((hl 1 j (by omega)).trans (hl 2 j (by omega)).symm), ← hw]
    push_cast
    ring
  rw [Wv_Wj P (hv hwf) (hz hwf), Wv_Wj P (hv hwf) (hz hwf), Wv_Wj P (hv hwf) (hz hwf),
    hM 0 (by norm_num), hM 1 (by norm_num), hM 2 (by norm_num),
    sum3 s1 (fun t => lin 5 t.2 (sN x)) (fun t j => fval P.ps (vecGet (nth P.verts t.1 []) j P.nb)),
    ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  have hf := form_val rb hwf x hR (fun i => ((bI f.val i : ℤ) : ℝ)) t.1
  simp only [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.reduceDiv, Nat.reduceMod] at hf
  have : (!₂[((bI f.val 0 : ℤ) : ℝ), ((bI f.val 1 : ℤ) : ℝ), ((bI f.val 2 : ℤ) : ℝ)] : PackLean.Formal.E3) = bT f := by
    ext i; fin_cases f <;> fin_cases i <;> simp [bI, nth, bT]
  rw [this] at hf
  simp only [rq, Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one]
  linear_combination (((LL P nb : ℤ) : ℝ) * (P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT f)))
    * lin 5 t.2 (sN x)) * hf

include hR hN in
/-- **The identity**: the dense polynomial `fastPoly` has the value of `mixPoly` (`mixPoly_eval`). -/
theorem fast_val (hkd : 0 < nb.kden) {qa : ℕ} (hq : 0 < qa) (sl : List (List (ℕ × List ℤ))) :
    WF5 P.ps (fastPoly P nb rb qa sl) ∧ pEval5 P.ps (fastPoly P nb rb qa sl) x
      = 4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv *
        (dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
          (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x))
          - ((nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden))) := by
  have hnd : (P.nden : ℝ) ≠ 0 := by exact_mod_cast hwf.nden.ne'
  have hT := T_val P nb rb qa sl (pairsOk hwf sl) (lenG hwf) (lenN hwf qa) (hz hwf) x
  have hfe := fast_eval P nb rb qa sl (fun k hk e he => (hT k hk e he).1) x
  refine ⟨hfe.1, ?_⟩
  have hreg := regroup P x (pairs P nb rb sl)
  simp only at hreg
  have step1 : pEval5 P.ps (fastPoly P nb rb qa sl) x
      = (fval P.ps (G P nb 0) + x 0 * fval P.ps (G P nb 1) + x 1 * fval P.ps (G P nb 2))
          * qEval (Nq P rb qa) (sR x) + ((pairs P nb rb sl).map fun p => Wv P p.1 x * Mv p.2 x).sum := by
    rw [hfe.2]
    rw [(hT 0 (by norm_num) 0 (by norm_num)).2]
    rw [(hT 0 (by norm_num) 1 (by norm_num)).2]
    rw [(hT 0 (by norm_num) 2 (by norm_num)).2]
    rw [(hT 1 (by norm_num) 0 (by norm_num)).2]
    rw [(hT 1 (by norm_num) 1 (by norm_num)).2]
    rw [(hT 1 (by norm_num) 2 (by norm_num)).2]
    rw [(hT 2 (by norm_num) 0 (by norm_num)).2]
    rw [(hT 2 (by norm_num) 1 (by norm_num)).2]
    rw [(hT 2 (by norm_num) 2 (by norm_num)).2]
    rw [(hT 3 (by norm_num) 0 (by norm_num)).2]
    rw [(hT 3 (by norm_num) 1 (by norm_num)).2]
    rw [(hT 3 (by norm_num) 2 (by norm_num)).2]
    rw [(hT 4 (by norm_num) 0 (by norm_num)).2]
    rw [(hT 4 (by norm_num) 1 (by norm_num)).2]
    rw [(hT 4 (by norm_num) 2 (by norm_num)).2]
    rw [(hT 5 (by norm_num) 0 (by norm_num)).2]
    rw [(hT 5 (by norm_num) 1 (by norm_num)).2]
    rw [(hT 5 (by norm_num) 2 (by norm_num)).2]
    simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, zero_add]
    linear_combination hreg
  rw [step1, G_val hwf qa hnd]
  simp only [pairs, List.map_append, List.sum_append, show List.range 3 = [0, 1, 2] from rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have s0 := slotN_val (nb := nb) hwf hR hnd (nth sl 0 [])
  have s1 := slotF_val (nb := nb) hwf hR hnd 0 (nth sl 1 [])
  have s2 := slotF_val (nb := nb) hwf hR hnd 1 (nth sl 2 [])
  have s3 := slotF_val (nb := nb) hwf hR hnd 3 (nth sl 3 [])
  simp only [Fin.val_zero, Fin.val_one, show ((3 : Fin 4) : ℕ) = 3 from rfl] at s1 s2 s3
  rw [sum_lin_wsum 5 qa hq _ _ (fun v => P.nden * P.dv * Nv * dot (pdir P nb x) (mv R (VV P v)))] at s0
  rw [sum_lin_wsum 5 qa hq _ _ (fun v => P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT 0))
    * (P.dv * Nv * dot (bT 0) (mv R (VV P v))))] at s1
  rw [sum_lin_wsum 5 qa hq _ _ (fun v => P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT 1))
    * (P.dv * Nv * dot (bT 1) (mv R (VV P v))))] at s2
  rw [sum_lin_wsum 5 qa hq _ _ (fun v => P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT 3))
    * (P.dv * Nv * dot (bT 3) (mv R (VV P v))))] at s3
  have fin : ((-(4 * (qa : ℤ) * P.dv) : ℤ) : ℝ) * ((fval P.ps P.c0.num * ((((P.beta.den : ℤ) * nb.kden : ℤ) : ℝ)
          * (P.nden * dot (pdir P nb x) (bT 2))) + (((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden : ℤ) : ℝ)
          + fval P.ps P.beta.num * ((((P.c0.den : ℤ) * nb.kden : ℤ) : ℝ) * nval P nb x 1))
          * qEval (rotQ (rboxQ P.rden rb)).2 (sR x))
      + ((4 * LL P nb : ℤ) : ℝ) * (qa * wsum (slotW 5 qa (nth sl 0 []) (sN x)) (fun v => P.nden * P.dv * Nv * dot (pdir P nb x) (mv R (VV P v))))
      + ((LL P nb : ℤ) : ℝ) * (qa * wsum (slotW 5 qa (nth sl 1 []) (sN x)) (fun v => P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT 0)) * (P.dv * Nv * dot (bT 0) (mv R (VV P v)))))
      + ((LL P nb : ℤ) : ℝ) * (qa * wsum (slotW 5 qa (nth sl 2 []) (sN x)) (fun v => P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT 1)) * (P.dv * Nv * dot (bT 1) (mv R (VV P v)))))
      + ((LL P nb : ℤ) : ℝ) * (qa * wsum (slotW 5 qa (nth sl 3 []) (sN x)) (fun v => P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT 3)) * (P.dv * Nv * dot (bT 3) (mv R (VV P v)))))
      = 4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv *
        (dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
          (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x))
          - ((nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden))) := by
    rw [hN]
    simp only [wsum_cmul, dualMix, Fin.sum_univ_four, faceSlots, sub_self, zero_mul, add_zero, nval, c0r,
      betar, LL]
    have hc0 : (P.c0.den : ℝ) ≠ 0 := by exact_mod_cast hwf.c0d.ne'
    have hbd : (P.beta.den : ℝ) ≠ 0 := by exact_mod_cast hwf.bd.ne'
    have hkd' : (nb.kden : ℝ) ≠ 0 := by exact_mod_cast hkd.ne'
    have hqa : (qa : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    ring
  linear_combination s0 + s1 + s2 + s3 + fin

end Main


end PackLean.RD2.MixFastSound
