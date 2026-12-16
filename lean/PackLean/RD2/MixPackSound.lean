import PackLean.RD2.MixFastSound

/-!
# RD2h (2026-11-29): the packed version `MixFast.Pack2` computes the dense polynomial

Written by hand (Claude, Opus 5.5). Design: `plan/RD2_leaf_rules.md` §18.

`Pack2.fastPoly` packs each component `i` of the field of the eighteen field-valued quadratics `T k e`
into one integer (`Σ_r q_r 2^{B · idx_r}`), adds and multiplies those integers, and reads the digits
back. With the check `Pack2.bndOk` (every coefficient is below `2^{B-1}` in absolute value) the
digits are the coefficients, and `Pack2.fastPoly = MixFast.fastPoly` (`pack_eq`).
-/

namespace PackLean.RD2.MixPackSound

open PackLean.D28 (FE fadd fsmul fofInt fzero Mono Poly loHi monoLb Prob NBox RBox rboxQ rotQ Quad
  nth vecGet qsmul)
open PackLean.Formal PackLean.Formal.FieldSem
open PackLean.RD2.MixFast
open PackLean.RD2.MixFast.Pack (pw cidx qidx digit)
open PackLean.RD2.MixFast.Pack2 (packQ bias blkP ac cub iadd amax pM nW nM pairs2 bndOk)
open PackLean.RD2.MixFastSound (LV lv_vadd lv_qF)

/-! ## 1. Components and packing -/

/-- The component `i` of a list of field elements. -/
def col (i : ℕ) (c : List FE) : List ℤ := c.map fun f => f.getD i 0

/-- A field-valued quadratic packed componentwise. -/
def pk (nb B : ℕ) (c : List FE) : List ℤ := (List.range nb).map fun i => packQ B (col i c)

theorem pw_mul (B k : ℕ) : pw (B * k) = (pw B) ^ k := by
  simp only [pw]; push_cast; rw [pow_mul]

theorem packQ_ten (B : ℕ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ) :
    packQ B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] = q0 + q1 * pw B + q2 * pw B ^ 4 + q3 * pw B ^ 16
      + q4 * pw B ^ 2 + q5 * pw B ^ 5 + q6 * pw B ^ 17 + q7 * pw B ^ 8 + q8 * pw B ^ 20
      + q9 * pw B ^ 32 := by
  simp only [packQ, qidx, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, pw_mul]
  simp only [pow_zero, pow_one]
  ring

theorem getD_fadd {x y : FE} (h : x.length = y.length) (n : ℕ) :
    (fadd x y).getD n 0 = x.getD n 0 + y.getD n 0 := by
  simp only [fadd, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rcases lt_or_ge n x.length with hn | hn
  · rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (h ▸ hn)]; simp
  · rw [List.getElem?_eq_none hn, List.getElem?_eq_none (h ▸ hn)]; simp

theorem getD_fsmul (r : ℤ) (w : FE) (n : ℕ) : (fsmul r w).getD n 0 = r * w.getD n 0 := by
  simp only [fsmul, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (w[n]?).eq_none_or_eq_some with h | ⟨a, h⟩ <;> simp [h]

theorem map_range_ext {n : ℕ} (l : List ℤ) (hl : l.length = n) :
    l = (List.range n).map fun i => l.getD i 0 := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, hl])
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]

theorem zipWith_range {n : ℕ} (g : ℕ → ℤ) (w : List ℤ) (hw : w.length = n) (f : ℤ → ℤ → ℤ) :
    List.zipWith f ((List.range n).map g) w = (List.range n).map fun i => f (g i) (w.getD i 0) := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp at h2; omega)]

variable {ps : List ℕ}


theorem ac_pk (B : ℕ) {nb : ℕ} (hnb : nb = 2 ^ ps.length) {a : List FE} (ha : LV ps 10 a) {w : FE}
    (hw : Len ps w) {q : Quad} (hq : q.length = 10) :
    ac (pk nb B a) w (packQ B q) = pk nb B (vadd a (qF w q)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := MixFastSound.lv10 ha
  match q, hq with
  | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], _ =>
    have hwl : w.length = nb := by rw [hw, hnb]
    unfold ac pk
    rw [zipWith_range _ w hwl]
    apply List.map_congr_left
    intro i _
    have e : ∀ (x : FE) (r : ℤ), Len ps x → (fadd x (fsmul r w)).getD i 0 = x.getD i 0 + r * w.getD i 0 := by
      intro x r hx
      rw [getD_fadd (by rw [hx]; simp only [fsmul, List.length_map]; exact hw.symm), getD_fsmul]
    simp only [col, vadd, qF, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
      e _ _ l0, e _ _ l1, e _ _ l2, e _ _ l3, e _ _ l4, e _ _ l5, e _ _ l6, e _ _ l7, e _ _ l8, e _ _ l9,
      packQ_ten]
    ring

/-- Eighteen lists in the order `3 k + e`. -/
def L18 (g : ℕ → ℕ → List ℤ) : List (List ℤ) := [g 0 0, g 0 1, g 0 2, g 1 0, g 1 1, g 1 2, g 2 0, g 2 1, g 2 2, g 3 0, g 3 1, g 3 2, g 4 0, g 4 1, g 4 2, g 5 0, g 5 1, g 5 2]

theorem addPair_pk (B : ℕ) {nb : ℕ} (hnb : nb = 2 ^ ps.length) (A : ℕ → ℕ → List FE)
    (hA : ∀ k < 6, ∀ e < 3, LV ps 10 (A k e)) (p : List FE × (Quad × Quad × Quad)) (hl : p.1.length = 6)
    (hW : ∀ k < 6, Len ps (nth p.1 k [])) (h1 : p.2.1.length = 10) (h2 : p.2.2.1.length = 10)
    (h3 : p.2.2.2.length = 10) :
    Pack2.addPair (L18 fun k e => pk nb B (A k e)) (p.1, pM B p.2)
      = L18 fun k e => pk nb B (vadd (A k e) (qF (nth p.1 k []) (sel e p.2))) := by
  obtain ⟨W, m1, m2, m3⟩ := p
  simp only at hl hW h1 h2 h3 ⊢
  match W, hl with
  | [w0, w1, w2, w3, w4, w5], _ =>
    have e0 := hW 0 (by norm_num); have e1 := hW 1 (by norm_num); have e2 := hW 2 (by norm_num)
    have e3 := hW 3 (by norm_num); have e4 := hW 4 (by norm_num); have e5 := hW 5 (by norm_num)
    simp only [nth, List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2 e3 e4 e5
    simp only [L18, Pack2.addPair, pM, sel, nth, List.getD_cons_zero, List.getD_cons_succ]
    simp only [ac_pk B hnb (hA 0 (by norm_num) 0 (by norm_num)) e0 h1,
      ac_pk B hnb (hA 0 (by norm_num) 1 (by norm_num)) e0 h2,
      ac_pk B hnb (hA 0 (by norm_num) 2 (by norm_num)) e0 h3,
      ac_pk B hnb (hA 1 (by norm_num) 0 (by norm_num)) e1 h1,
      ac_pk B hnb (hA 1 (by norm_num) 1 (by norm_num)) e1 h2,
      ac_pk B hnb (hA 1 (by norm_num) 2 (by norm_num)) e1 h3,
      ac_pk B hnb (hA 2 (by norm_num) 0 (by norm_num)) e2 h1,
      ac_pk B hnb (hA 2 (by norm_num) 1 (by norm_num)) e2 h2,
      ac_pk B hnb (hA 2 (by norm_num) 2 (by norm_num)) e2 h3,
      ac_pk B hnb (hA 3 (by norm_num) 0 (by norm_num)) e3 h1,
      ac_pk B hnb (hA 3 (by norm_num) 1 (by norm_num)) e3 h2,
      ac_pk B hnb (hA 3 (by norm_num) 2 (by norm_num)) e3 h3,
      ac_pk B hnb (hA 4 (by norm_num) 0 (by norm_num)) e4 h1,
      ac_pk B hnb (hA 4 (by norm_num) 1 (by norm_num)) e4 h2,
      ac_pk B hnb (hA 4 (by norm_num) 2 (by norm_num)) e4 h3,
      ac_pk B hnb (hA 5 (by norm_num) 0 (by norm_num)) e5 h1,
      ac_pk B hnb (hA 5 (by norm_num) 1 (by norm_num)) e5 h2,
      ac_pk B hnb (hA 5 (by norm_num) 2 (by norm_num)) e5 h3]

theorem fold_pk (B : ℕ) {nb : ℕ} (hnb : nb = 2 ^ ps.length) :
    ∀ (prs : List (List FE × (Quad × Quad × Quad))) (A : ℕ → ℕ → List FE),
    (∀ k < 6, ∀ e < 3, LV ps 10 (A k e)) →
    (∀ p ∈ prs, p.1.length = 6 ∧ (∀ k < 6, Len ps (nth p.1 k [])) ∧ p.2.1.length = 10 ∧
      p.2.2.1.length = 10 ∧ p.2.2.2.length = 10) →
    (prs.map fun p => (p.1, pM B p.2)).foldl Pack2.addPair (L18 fun k e => pk nb B (A k e))
      = L18 fun k e => pk nb B (prs.foldl (fun acc p => vadd acc (qF (nth p.1 k []) (sel e p.2))) (A k e))
  | [], A, _, _ => by simp
  | p :: prs, A, hA, hp => by
    obtain ⟨hl, hW, h1, h2, h3⟩ := hp p List.mem_cons_self
    simp only [List.map_cons, List.foldl_cons]
    rw [addPair_pk B hnb A hA p hl hW h1 h2 h3]
    refine fold_pk B hnb prs _ (fun k hk e he => lv_vadd (hA k hk e he) ?_)
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have := lv_qF (hW k hk) (sel e p.2)
    have hs : (sel e p.2).length = 10 := by interval_cases e <;> assumption
    rwa [hs] at this

/-! ## 2. The eighteen packed `T k e` -/

theorem pk_qF (B : ℕ) {nb : ℕ} {g : FE} (hg : g.length = nb) {q : Quad} (hq : q.length = 10) :
    pk nb B (qF g q) = g.map (· * packQ B q) := by
  match q, hq with
  | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], _ =>
    rw [map_range_ext (n := nb) (g.map (· * packQ B _)) (by simp [hg])]
    unfold pk
    apply List.map_congr_left
    intro i _
    have e : ∀ (r : ℤ), (g.map (· * packQ B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9])).getD i 0
        = g.getD i 0 * packQ B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] := by
      intro _
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases (g[i]?).eq_none_or_eq_some with h | ⟨a, h⟩ <;> simp [h]
    rw [e 0]
    simp only [col, qF, List.map_cons, List.map_nil, getD_fsmul, packQ_ten]
    ring

theorem pk_zero (B nb : ℕ) : pk nb B (List.replicate 10 (fzero nb)) = List.replicate nb 0 := by
  have e : ∀ i, (fzero nb).getD i 0 = 0 := by
    intro i; simp [fzero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  rw [map_range_ext (n := nb) (List.replicate nb (0 : ℤ)) (by simp)]
  unfold pk
  apply List.map_congr_left
  intro i _
  simp only [col, List.replicate, List.map_cons, List.map_nil, e, packQ_ten]
  simp

section AllT

open PackLean.Formal.TetFar (WF)
variable {P : Prob} (hwf : WF P) (B : ℕ) (nb : NBox) (rb : RBox) (qa : ℕ) (sl : List (List (ℕ × List ℤ)))
include hwf

theorem pairs_six : ∀ p ∈ pairs P nb rb sl, p.1.length = 6 := by
  intro p hp
  simp only [pairs, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;> simp [Wj]

theorem allT_eq : Pack2.allT B P nb rb qa sl = L18 fun k e => pk P.nb B (T P nb rb qa sl k e) := by
  have hz := MixFastSound.hz hwf
  have hok := MixFastSound.pairsOk (nb := nb) (rb := rb) hwf sl
  have hG := MixFastSound.lenG (nb := nb) hwf
  have hN := MixFastSound.lenN (rb := rb) hwf qa
  have hA : ∀ k < 6, ∀ e < 3, LV P.ps 10
      (if k = 0 then qF (G P nb e) (Nq P rb qa) else List.replicate 10 (fzero P.nb)) := by
    intro k hk e he
    split_ifs
    · have := lv_qF (hG e he) (Nq P rb qa); rwa [hN] at this
    · exact ⟨by simp, fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hz⟩
  have hfold := fold_pk B hwf.nb (pairs P nb rb sl) _ hA (fun p hp =>
    ⟨pairs_six hwf nb rb sl p hp, (hok p hp).1, (hok p hp).2.1, (hok p hp).2.2.1, (hok p hp).2.2.2⟩)
  have hGl : ∀ e < 3, (G P nb e).length = P.nb := fun e he => by rw [hG e he, hwf.nb]
  have init : ([(G P nb 0).map (· * packQ B (Nq P rb qa)), (G P nb 1).map (· * packQ B (Nq P rb qa)),
      (G P nb 2).map (· * packQ B (Nq P rb qa))] ++ List.replicate 15 (List.replicate P.nb (0 : ℤ)))
      = L18 fun k e => pk P.nb B
          (if k = 0 then qF (G P nb e) (Nq P rb qa) else List.replicate 10 (fzero P.nb)) := by
    simp only [L18, ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, pk_zero,
      pk_qF B (hGl 0 (by norm_num)) hN, pk_qF B (hGl 1 (by norm_num)) hN, pk_qF B (hGl 2 (by norm_num)) hN]
    rfl
  simp only [Pack2.allT, pairs2]
  rw [init, hfold]
  rfl

end AllT

/-! ## 3. Reading the digits back -/

/-- A field-valued cubic packed componentwise (`cidx`). -/
def packC (B : ℕ) (q : List ℤ) : ℤ := (List.zip q cidx).foldl (fun acc t => acc + t.1 * pw (B * t.2)) 0

theorem ofDigits_div_mod {b : ℕ} (hb : 0 < b) : ∀ (D : List ℕ), (∀ d ∈ D, d < b) →
    ∀ j, Nat.ofDigits b D / b ^ j % b = D.getD j 0
  | [], _, j => by simp
  | d :: D, h, 0 => by
    simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h d List.mem_cons_self)]
  | d :: D, h, j + 1 => by
    simp only [Nat.ofDigits_cons, List.getD_cons_succ]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (h d List.mem_cons_self), zero_add]
    exact ofDigits_div_mod hb D (fun x hx => h x (List.mem_cons_of_mem _ hx)) j

theorem digit_of (B : ℕ) (D : List ℕ) (hD : ∀ d ∈ D, d < 2 ^ B) (r : ℕ) :
    digit B (Nat.ofDigits (2 ^ B) D) (r * B) = (D.getD r 0 : ℤ) - ((2 ^ (B - 1) : ℕ) : ℤ) := by
  simp only [digit]
  rw [Nat.shiftRight_eq_div_pow, mul_comm r B, pow_mul, ofDigits_div_mod (by positivity) D hD r]

theorem dec20 (B : ℕ) (hB : 1 ≤ B) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 : ℤ)
    (hq : ∀ z ∈ [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19], |z| < ((2 ^ (B - 1) : ℕ) : ℤ)) :
    cidx.map (fun r => digit B (packC B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19] + (bias B : ℤ)).toNat (r * B)) = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19] := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ (B - 1) := ⟨_, rfl⟩
  have h2 : 2 ^ B = 2 * H := by rw [hH, ← pow_succ']; congr 1; omega
  have hpos : 0 < H := by rw [hH]; positivity
  rw [← hH] at hq
  have a0 := abs_lt.1 (hq q0 (by simp))
  have n0 : 0 ≤ q0 + (H : ℤ) := by linarith [a0.1]
  have u0 : (q0 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a1 := abs_lt.1 (hq q1 (by simp))
  have n1 : 0 ≤ q1 + (H : ℤ) := by linarith [a1.1]
  have u1 : (q1 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a2 := abs_lt.1 (hq q2 (by simp))
  have n2 : 0 ≤ q2 + (H : ℤ) := by linarith [a2.1]
  have u2 : (q2 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a3 := abs_lt.1 (hq q3 (by simp))
  have n3 : 0 ≤ q3 + (H : ℤ) := by linarith [a3.1]
  have u3 : (q3 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a4 := abs_lt.1 (hq q4 (by simp))
  have n4 : 0 ≤ q4 + (H : ℤ) := by linarith [a4.1]
  have u4 : (q4 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a5 := abs_lt.1 (hq q5 (by simp))
  have n5 : 0 ≤ q5 + (H : ℤ) := by linarith [a5.1]
  have u5 : (q5 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a6 := abs_lt.1 (hq q6 (by simp))
  have n6 : 0 ≤ q6 + (H : ℤ) := by linarith [a6.1]
  have u6 : (q6 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a7 := abs_lt.1 (hq q7 (by simp))
  have n7 : 0 ≤ q7 + (H : ℤ) := by linarith [a7.1]
  have u7 : (q7 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a8 := abs_lt.1 (hq q8 (by simp))
  have n8 : 0 ≤ q8 + (H : ℤ) := by linarith [a8.1]
  have u8 : (q8 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a9 := abs_lt.1 (hq q9 (by simp))
  have n9 : 0 ≤ q9 + (H : ℤ) := by linarith [a9.1]
  have u9 : (q9 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a10 := abs_lt.1 (hq q10 (by simp))
  have n10 : 0 ≤ q10 + (H : ℤ) := by linarith [a10.1]
  have u10 : (q10 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a11 := abs_lt.1 (hq q11 (by simp))
  have n11 : 0 ≤ q11 + (H : ℤ) := by linarith [a11.1]
  have u11 : (q11 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a12 := abs_lt.1 (hq q12 (by simp))
  have n12 : 0 ≤ q12 + (H : ℤ) := by linarith [a12.1]
  have u12 : (q12 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a13 := abs_lt.1 (hq q13 (by simp))
  have n13 : 0 ≤ q13 + (H : ℤ) := by linarith [a13.1]
  have u13 : (q13 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a14 := abs_lt.1 (hq q14 (by simp))
  have n14 : 0 ≤ q14 + (H : ℤ) := by linarith [a14.1]
  have u14 : (q14 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a15 := abs_lt.1 (hq q15 (by simp))
  have n15 : 0 ≤ q15 + (H : ℤ) := by linarith [a15.1]
  have u15 : (q15 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a16 := abs_lt.1 (hq q16 (by simp))
  have n16 : 0 ≤ q16 + (H : ℤ) := by linarith [a16.1]
  have u16 : (q16 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a17 := abs_lt.1 (hq q17 (by simp))
  have n17 : 0 ≤ q17 + (H : ℤ) := by linarith [a17.1]
  have u17 : (q17 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a18 := abs_lt.1 (hq q18 (by simp))
  have n18 : 0 ≤ q18 + (H : ℤ) := by linarith [a18.1]
  have u18 : (q18 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a19 := abs_lt.1 (hq q19 (by simp))
  have n19 : 0 ≤ q19 + (H : ℤ) := by linarith [a19.1]
  have u19 : (q19 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have hhb : H < 2 ^ B := by rw [h2]; omega
  have key : packC B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19] + (bias B : ℤ) = ((Nat.ofDigits (2 ^ B) ((q0 + (H : ℤ)).toNat :: (q1 + (H : ℤ)).toNat :: (q4 + (H : ℤ)).toNat :: (q10 + (H : ℤ)).toNat :: (q2 + (H : ℤ)).toNat :: (q5 + (H : ℤ)).toNat :: (q11 + (H : ℤ)).toNat :: H :: (q7 + (H : ℤ)).toNat :: (q13 + (H : ℤ)).toNat :: H :: H :: (q16 + (H : ℤ)).toNat :: H :: H :: H :: (q3 + (H : ℤ)).toNat :: (q6 + (H : ℤ)).toNat :: (q12 + (H : ℤ)).toNat :: H :: (q8 + (H : ℤ)).toNat :: (q14 + (H : ℤ)).toNat :: H :: H :: (q17 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: (q9 + (H : ℤ)).toNat :: (q15 + (H : ℤ)).toNat :: H :: H :: (q18 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: (q19 + (H : ℤ)).toNat :: []) : ℕ) : ℤ) := by
    rw [Nat.coe_ofDigits]
    simp only [Nat.ofDigits, Nat.cast_add, Nat.cast_mul]
    simp only [Int.toNat_of_nonneg n0, Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2, Int.toNat_of_nonneg n3, Int.toNat_of_nonneg n4, Int.toNat_of_nonneg n5, Int.toNat_of_nonneg n6, Int.toNat_of_nonneg n7, Int.toNat_of_nonneg n8, Int.toNat_of_nonneg n9, Int.toNat_of_nonneg n10, Int.toNat_of_nonneg n11, Int.toNat_of_nonneg n12, Int.toNat_of_nonneg n13, Int.toNat_of_nonneg n14, Int.toNat_of_nonneg n15, Int.toNat_of_nonneg n16, Int.toNat_of_nonneg n17, Int.toNat_of_nonneg n18, Int.toNat_of_nonneg n19]
    simp only [bias, packC, cidx, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
      Nat.coe_ofDigits, List.replicate, Nat.ofDigits, pw_mul, ← hH]
    simp only [pw]
    push_cast
    ring
  rw [key, Int.toNat_natCast]
  have hD : ∀ d ∈ ((q0 + (H : ℤ)).toNat :: (q1 + (H : ℤ)).toNat :: (q4 + (H : ℤ)).toNat :: (q10 + (H : ℤ)).toNat :: (q2 + (H : ℤ)).toNat :: (q5 + (H : ℤ)).toNat :: (q11 + (H : ℤ)).toNat :: H :: (q7 + (H : ℤ)).toNat :: (q13 + (H : ℤ)).toNat :: H :: H :: (q16 + (H : ℤ)).toNat :: H :: H :: H :: (q3 + (H : ℤ)).toNat :: (q6 + (H : ℤ)).toNat :: (q12 + (H : ℤ)).toNat :: H :: (q8 + (H : ℤ)).toNat :: (q14 + (H : ℤ)).toNat :: H :: H :: (q17 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: (q9 + (H : ℤ)).toNat :: (q15 + (H : ℤ)).toNat :: H :: H :: (q18 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: (q19 + (H : ℤ)).toNat :: []), d < 2 ^ B := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simp only [cidx, List.map_cons, List.map_nil, digit_of B _ hD]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Int.toNat_of_nonneg n0, Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2, Int.toNat_of_nonneg n3, Int.toNat_of_nonneg n4, Int.toNat_of_nonneg n5, Int.toNat_of_nonneg n6, Int.toNat_of_nonneg n7, Int.toNat_of_nonneg n8, Int.toNat_of_nonneg n9, Int.toNat_of_nonneg n10, Int.toNat_of_nonneg n11, Int.toNat_of_nonneg n12, Int.toNat_of_nonneg n13, Int.toNat_of_nonneg n14, Int.toNat_of_nonneg n15, Int.toNat_of_nonneg n16, Int.toNat_of_nonneg n17, Int.toNat_of_nonneg n18, Int.toNat_of_nonneg n19, ← hH]
  simp

theorem dec10 (B : ℕ) (hB : 1 ≤ B) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ)
    (hq : ∀ z ∈ [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9], |z| < ((2 ^ (B - 1) : ℕ) : ℤ)) :
    qidx.map (fun r => digit B (packQ B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] + (bias B : ℤ)).toNat (r * B)) = [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ (B - 1) := ⟨_, rfl⟩
  have h2 : 2 ^ B = 2 * H := by rw [hH, ← pow_succ']; congr 1; omega
  have hpos : 0 < H := by rw [hH]; positivity
  rw [← hH] at hq
  have a0 := abs_lt.1 (hq q0 (by simp))
  have n0 : 0 ≤ q0 + (H : ℤ) := by linarith [a0.1]
  have u0 : (q0 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a1 := abs_lt.1 (hq q1 (by simp))
  have n1 : 0 ≤ q1 + (H : ℤ) := by linarith [a1.1]
  have u1 : (q1 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a2 := abs_lt.1 (hq q2 (by simp))
  have n2 : 0 ≤ q2 + (H : ℤ) := by linarith [a2.1]
  have u2 : (q2 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a3 := abs_lt.1 (hq q3 (by simp))
  have n3 : 0 ≤ q3 + (H : ℤ) := by linarith [a3.1]
  have u3 : (q3 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a4 := abs_lt.1 (hq q4 (by simp))
  have n4 : 0 ≤ q4 + (H : ℤ) := by linarith [a4.1]
  have u4 : (q4 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a5 := abs_lt.1 (hq q5 (by simp))
  have n5 : 0 ≤ q5 + (H : ℤ) := by linarith [a5.1]
  have u5 : (q5 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a6 := abs_lt.1 (hq q6 (by simp))
  have n6 : 0 ≤ q6 + (H : ℤ) := by linarith [a6.1]
  have u6 : (q6 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a7 := abs_lt.1 (hq q7 (by simp))
  have n7 : 0 ≤ q7 + (H : ℤ) := by linarith [a7.1]
  have u7 : (q7 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a8 := abs_lt.1 (hq q8 (by simp))
  have n8 : 0 ≤ q8 + (H : ℤ) := by linarith [a8.1]
  have u8 : (q8 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have a9 := abs_lt.1 (hq q9 (by simp))
  have n9 : 0 ≤ q9 + (H : ℤ) := by linarith [a9.1]
  have u9 : (q9 + (H : ℤ)).toNat < 2 ^ B := by rw [h2]; omega
  have hhb : H < 2 ^ B := by rw [h2]; omega
  have key : packQ B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] + (bias B : ℤ) = ((Nat.ofDigits (2 ^ B) ((q0 + (H : ℤ)).toNat :: (q1 + (H : ℤ)).toNat :: (q4 + (H : ℤ)).toNat :: H :: (q2 + (H : ℤ)).toNat :: (q5 + (H : ℤ)).toNat :: H :: H :: (q7 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: (q3 + (H : ℤ)).toNat :: (q6 + (H : ℤ)).toNat :: H :: H :: (q8 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: (q9 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: []) : ℕ) : ℤ) := by
    rw [Nat.coe_ofDigits]
    simp only [Nat.ofDigits, Nat.cast_add, Nat.cast_mul]
    simp only [Int.toNat_of_nonneg n0, Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2, Int.toNat_of_nonneg n3, Int.toNat_of_nonneg n4, Int.toNat_of_nonneg n5, Int.toNat_of_nonneg n6, Int.toNat_of_nonneg n7, Int.toNat_of_nonneg n8, Int.toNat_of_nonneg n9]
    simp only [bias, packQ, qidx, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
      Nat.coe_ofDigits, List.replicate, Nat.ofDigits, pw_mul, ← hH]
    simp only [pw]
    push_cast
    ring
  rw [key, Int.toNat_natCast]
  have hD : ∀ d ∈ ((q0 + (H : ℤ)).toNat :: (q1 + (H : ℤ)).toNat :: (q4 + (H : ℤ)).toNat :: H :: (q2 + (H : ℤ)).toNat :: (q5 + (H : ℤ)).toNat :: H :: H :: (q7 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: (q3 + (H : ℤ)).toNat :: (q6 + (H : ℤ)).toNat :: H :: H :: (q8 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: (q9 + (H : ℤ)).toNat :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: H :: []), d < 2 ^ B := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  simp only [qidx, List.map_cons, List.map_nil, digit_of B _ hD]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Int.toNat_of_nonneg n0, Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2, Int.toNat_of_nonneg n3, Int.toNat_of_nonneg n4, Int.toNat_of_nonneg n5, Int.toNat_of_nonneg n6, Int.toNat_of_nonneg n7, Int.toNat_of_nonneg n8, Int.toNat_of_nonneg n9, ← hH]
  simp

theorem packC_twenty (B : ℕ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 : ℤ) :
    packC B [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19] = q0 * pw B ^ 0 + q1 * pw B ^ 1 + q2 * pw B ^ 4 + q3 * pw B ^ 16 + q4 * pw B ^ 2 + q5 * pw B ^ 5 + q6 * pw B ^ 17 + q7 * pw B ^ 8 + q8 * pw B ^ 20 + q9 * pw B ^ 32 + q10 * pw B ^ 3 + q11 * pw B ^ 6 + q12 * pw B ^ 18 + q13 * pw B ^ 9 + q14 * pw B ^ 21 + q15 * pw B ^ 33 + q16 * pw B ^ 12 + q17 * pw B ^ 24 + q18 * pw B ^ 36 + q19 * pw B ^ 48 := by
  simp only [packC, cidx, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, pw_mul]
  ring

/-! ## 4. The blocks -/

theorem zip2_range {n : ℕ} (g g' : ℕ → ℤ) (f : ℤ → ℤ → ℤ) :
    List.zipWith f ((List.range n).map g) ((List.range n).map g') = (List.range n).map fun i => f (g i) (g' i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem transpose_dec {nb : ℕ} (F : ℕ → ℕ → ℤ) : ∀ (L : List ℕ) (cs : List FE), (∀ c ∈ cs, c.length = nb) →
    (∀ i, L.map (F i) = cs.map fun c => c.getD i 0) → L.map (fun r => (List.range nb).map fun i => F i r) = cs
  | [], [], _, _ => rfl
  | [], c :: cs, _, h => by have := h 0; simp at this
  | r :: L, [], _, h => by have := h 0; simp at this
  | r :: L, c :: cs, hl, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    refine ⟨?_, transpose_dec F L cs (fun c' hc => hl c' (List.mem_cons_of_mem _ hc)) (fun i => (h i).2)⟩
    rw [map_range_ext (n := nb) c (hl c List.mem_cons_self)]
    exact List.map_congr_left (fun i _ => (h i).1)

variable {ps : List ℕ}

theorem len_eq {x y : FE} (hx : Len ps x) (hy : Len ps y) : x.length = y.length := hx.trans hy.symm

theorem getD_fadd' {x y : FE} (hx : Len ps x) (hy : Len ps y) (n : ℕ) :
    (fadd x y).getD n 0 = x.getD n 0 + y.getD n 0 := getD_fadd (len_eq hx hy) n

theorem pw_mul' (B k : ℕ) : pw (k * B) = (pw B) ^ k := by rw [mul_comm]; exact pw_mul B k

theorem cub_pk (B : ℕ) {nb : ℕ} (hnb : nb = 2 ^ ps.length) {a b c d : List FE} (ha : LV ps 10 a)
    (hb : LV ps 10 b) (hc : LV ps 10 c) (hd : LV ps 10 d) :
    cub B (pk nb B a) (pk nb B b) (pk nb B c) (pk nb B d)
      = (List.range nb).map fun i => packC B (col i (cubS a b c d)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := MixFastSound.lv10 hc
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := MixFastSound.lv10 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := MixFastSound.lv10 hb
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rfl, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := MixFastSound.lv10 hd
  unfold cub pk
  rw [zip2_range, zip2_range, zip2_range]
  apply List.map_congr_left
  intro i _
  simp only [col, cubS, List.map_cons, List.map_nil, packQ_ten, packC_twenty, getD_fadd' (ps := ps), len_fadd,
    pw_mul', *]
  ring

theorem iadd_pk (B : ℕ) {nb : ℕ} {a b : List FE} (ha : LV ps 10 a) (hb : LV ps 10 b) :
    iadd (pk nb B a) (pk nb B b) = pk nb B (vadd a b) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := MixFastSound.lv10 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := MixFastSound.lv10 hb
  unfold iadd pk
  rw [zip2_range]
  apply List.map_congr_left
  intro i _
  simp only [col, vadd, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, packQ_ten,
    getD_fadd' (ps := ps), *]
  ring

/-- Every component of every entry is at most `b`. -/
def EB (b : ℤ) (C : List FE) : Prop := ∀ f ∈ C, ∀ i, |f.getD i 0| ≤ b

theorem blk_dec20 (B : ℕ) (hB : 1 ≤ B) {nb : ℕ} {C : List FE} (hl : C.length = 20) (hn : ∀ c ∈ C, c.length = nb)
    (hb : ∀ c ∈ C, ∀ i, |c.getD i 0| < ((2 ^ (B - 1) : ℕ) : ℤ)) (e : List ℕ) :
    blkP B e 20 ((List.range nb).map fun i => packC B (col i C)) = MixFast.blk e C := by
  unfold blkP MixFast.blk
  simp only [show cmon.take 20 = cmon from rfl, show cidx.take 20 = cidx from rfl]
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply transpose_dec _ _ C hn
  intro i
  match C, hl with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    have := dec20 B hB (c0.getD i 0) (c1.getD i 0) (c2.getD i 0) (c3.getD i 0) (c4.getD i 0) (c5.getD i 0) (c6.getD i 0) (c7.getD i 0) (c8.getD i 0) (c9.getD i 0) (c10.getD i 0) (c11.getD i 0) (c12.getD i 0) (c13.getD i 0) (c14.getD i 0) (c15.getD i 0) (c16.getD i 0) (c17.getD i 0) (c18.getD i 0) (c19.getD i 0) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb.1 i, hb.2.1 i, hb.2.2.1 i, hb.2.2.2.1 i, hb.2.2.2.2.1 i, hb.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i⟩)
    exact this

theorem blk_dec10 (B : ℕ) (hB : 1 ≤ B) {nb : ℕ} {C : List FE} (hl : C.length = 10) (hn : ∀ c ∈ C, c.length = nb)
    (hb : ∀ c ∈ C, ∀ i, |c.getD i 0| < ((2 ^ (B - 1) : ℕ) : ℤ)) (e : List ℕ) :
    blkP B e 10 (pk nb B C) = MixFast.blk e C := by
  have hz : MixFast.blk e C = List.zip ((cmon.take 10).map fun m => e ++ m) C := by
    match C, hl with
    | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], _ => rfl
  rw [hz]
  unfold blkP pk
  simp only [show cidx.take 10 = qidx from rfl]
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply transpose_dec _ _ C hn
  intro i
  match C, hl with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    have := dec10 B hB (c0.getD i 0) (c1.getD i 0) (c2.getD i 0) (c3.getD i 0) (c4.getD i 0) (c5.getD i 0) (c6.getD i 0) (c7.getD i 0) (c8.getD i 0) (c9.getD i 0) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hb.1 i, hb.2.1 i, hb.2.2.1 i, hb.2.2.2.1 i, hb.2.2.2.2.1 i, hb.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.1 i, hb.2.2.2.2.2.2.2.2.2 i⟩)
    exact this

/-! ## 5. No overflow -/

theorem fmax_spec {α : Type*} (g : α → ℕ) : ∀ (l : List α) (acc : ℕ),
    acc ≤ l.foldl (fun a x => max a (g x)) acc ∧ ∀ x ∈ l, g x ≤ l.foldl (fun a x => max a (g x)) acc
  | [], acc => by simp
  | y :: l, acc => by
    have ih := fmax_spec g l (max acc (g y))
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (le_max_left _ _) ih.1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) ih.1
    · exact ih.2 x hx

theorem amax_ge {l : List ℤ} {z : ℤ} (hz : z ∈ l) : z.natAbs ≤ amax l := (fmax_spec Int.natAbs l 0).2 z hz

theorem getD_le {f : List ℤ} {b : ℕ} (h : ∀ z ∈ f, z.natAbs ≤ b) (i : ℕ) : |f.getD i 0| ≤ (b : ℤ) := by
  rw [List.getD_eq_getElem?_getD]
  rcases (f[i]?).eq_none_or_eq_some with hi | ⟨a, hi⟩
  · simp [hi]
  · simp only [hi, Option.getD_some]
    have := h a (List.mem_of_getElem? hi)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem nW_ge {prs : List (List FE × (Quad × Quad × Quad))} {p : List FE × (Quad × Quad × Quad)} (hp : p ∈ prs)
    {f : FE} (hf : f ∈ p.1) : ∀ z ∈ f, z.natAbs ≤ nW prs := by
  intro z hz
  have h1 := (fmax_spec (fun p : List FE × (Quad × Quad × Quad) => p.1.foldl (fun b f => max b (amax f)) 0)
    prs 0).2 p hp
  have h2 := (fmax_spec amax p.1 0).2 f hf
  exact le_trans (amax_ge hz) (le_trans h2 h1)

theorem nM_ge {prs : List (List FE × (Quad × Quad × Quad))} {p : List FE × (Quad × Quad × Quad)} (hp : p ∈ prs)
    (e : ℕ) : ∀ z ∈ sel e p.2, z.natAbs ≤ nM prs := by
  intro z hz
  have h1 := (fmax_spec (fun p : List FE × (Quad × Quad × Quad) =>
    max (amax p.2.1) (max (amax p.2.2.1) (amax p.2.2.2))) prs 0).2 p hp
  refine le_trans ?_ h1
  show z.natAbs ≤ max (amax p.2.1) (max (amax p.2.2.1) (amax p.2.2.2))
  rcases e with _ | _ | e
  · exact le_trans (amax_ge hz) (le_max_left _ _)
  · exact le_trans (amax_ge hz) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (amax_ge hz) (le_trans (le_max_right _ _) (le_max_right _ _))

variable {ps : List ℕ}

theorem eb_vadd {b1 b2 : ℤ} : ∀ {a c : List FE}, a.length = c.length → (∀ x ∈ a, Len ps x) → (∀ x ∈ c, Len ps x) →
    EB b1 a → EB b2 c → EB (b1 + b2) (vadd a c)
  | [], [], _, _, _, _, _ => by simp [EB, vadd]
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | x :: a, y :: c, h, la, lc, ha, hc => by
    have ih := eb_vadd (a := a) (c := c) (by simpa using h) (fun z hz => la z (List.mem_cons_of_mem _ hz))
      (fun z hz => lc z (List.mem_cons_of_mem _ hz)) (fun f hf => ha f (List.mem_cons_of_mem _ hf))
      (fun f hf => hc f (List.mem_cons_of_mem _ hf))
    intro f hf i
    simp only [vadd, List.zipWith_cons_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rw [getD_fadd' (la x List.mem_cons_self) (lc y List.mem_cons_self)]
      exact le_trans (abs_add_le _ _) (add_le_add (ha x List.mem_cons_self i) (hc y List.mem_cons_self i))
    · exact ih f hf i

theorem eb_qF {w : FE} {bw bm : ℤ} (hw : ∀ i, |w.getD i 0| ≤ bw) : ∀ {q : Quad}, (∀ z ∈ q, |z| ≤ bm) →
    EB (bm * bw) (qF w q)
  | [], _ => by simp [EB, qF]
  | r :: q, hq => by
    intro f hf i
    simp only [qF, List.map_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rw [getD_fsmul, abs_mul]
      exact mul_le_mul (hq r List.mem_cons_self) (hw i) (abs_nonneg _) (le_trans (abs_nonneg _) (hq r List.mem_cons_self))
    · exact eb_qF hw (fun z hz => hq z (List.mem_cons_of_mem _ hz)) f hf i

theorem eb_mono {b b' : ℤ} {C : List FE} (h : EB b C) (hb : b ≤ b') : EB b' C :=
  fun f hf i => le_trans (h f hf i) hb

theorem T_eb (k e : ℕ) {bw bm : ℤ} : ∀ (prs : List (List FE × (Quad × Quad × Quad))) (acc : List FE) (b0 : ℤ),
    LV ps 10 acc → EB b0 acc →
    (∀ p ∈ prs, Len ps (nth p.1 k []) ∧ (sel e p.2).length = 10 ∧ (∀ i, |(nth p.1 k []).getD i 0| ≤ bw) ∧
      (∀ z ∈ sel e p.2, |z| ≤ bm)) →
    EB (b0 + prs.length * (bm * bw)) (prs.foldl (fun acc p => vadd acc (qF (nth p.1 k []) (sel e p.2))) acc)
  | [], acc, b0, _, h, _ => by simpa using h
  | p :: prs, acc, b0, hl, h, hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hp p List.mem_cons_self
    have hq : LV ps 10 (qF (nth p.1 k []) (sel e p.2)) := by have := lv_qF h1 (sel e p.2); rwa [h2] at this
    have hv := eb_vadd (hl.1.trans hq.1.symm) hl.2 hq.2 h (eb_qF h3 h4)
    have ih := T_eb k e prs _ _ (lv_vadd hl hq) hv (fun q hq' => hp q (List.mem_cons_of_mem _ hq'))
    simp only [List.foldl_cons, List.length_cons]
    refine eb_mono ih (le_of_eq ?_)
    push_cast
    ring

theorem lv_cubS {c u1 u2 u3 : List FE} (hc : LV ps 10 c) (h1 : LV ps 10 u1) (h2 : LV ps 10 u2)
    (h3 : LV ps 10 u3) : LV ps 20 (cubS c u1 u2 u3) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := MixFastSound.lv10 hc
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := MixFastSound.lv10 h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := MixFastSound.lv10 h2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rfl, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := MixFastSound.lv10 h3
  refine ⟨rfl, ?_⟩
  intro f hf
  simp only [cubS, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp only [len_fadd, *]

theorem ab1 {x b : ℤ} (hx : |x| ≤ b) (hb : 0 ≤ b) : |x| ≤ 3 * b := by linarith
theorem ab2 {x y b : ℤ} (hx : |x| ≤ b) (hy : |y| ≤ b) (hb : 0 ≤ b) : |x + y| ≤ 3 * b := by
  have := abs_add_le x y; linarith
theorem ab3 {x y z b : ℤ} (hx : |x| ≤ b) (hy : |y| ≤ b) (hz : |z| ≤ b) : |x + (y + z)| ≤ 3 * b := by
  have := abs_add_le x (y + z); have := abs_add_le y z; linarith

theorem g1 {x : FE} {i : ℕ} {b : ℤ} (hb : 0 ≤ b) (hx : |x.getD i 0| ≤ b) : |x.getD i 0| ≤ 3 * b := by
  linarith
theorem g2 {x y : FE} {i : ℕ} {b : ℤ} (hb : 0 ≤ b) (lx : Len ps x) (ly : Len ps y) (hx : |x.getD i 0| ≤ b)
    (hy : |y.getD i 0| ≤ b) : |(fadd x y).getD i 0| ≤ 3 * b := by
  rw [getD_fadd' lx ly]; have := abs_add_le (x.getD i 0) (y.getD i 0); linarith
theorem g3 {x y z : FE} {i : ℕ} {b : ℤ} (lx : Len ps x) (ly : Len ps y) (lz : Len ps z)
    (hx : |x.getD i 0| ≤ b) (hy : |y.getD i 0| ≤ b) (hz : |z.getD i 0| ≤ b) :
    |(fadd x (fadd y z)).getD i 0| ≤ 3 * b := by
  rw [getD_fadd' lx (len_fadd ly lz), getD_fadd' ly lz]
  have := abs_add_le (x.getD i 0) (y.getD i 0 + z.getD i 0); have := abs_add_le (y.getD i 0) (z.getD i 0)
  linarith

theorem eb_cubS {b : ℤ} (hb0 : 0 ≤ b) {c u1 u2 u3 : List FE} (hc : LV ps 10 c) (h1 : LV ps 10 u1)
    (h2 : LV ps 10 u2) (h3 : LV ps 10 u3) (ec : EB b c) (e1 : EB b u1) (e2 : EB b u2) (e3 : EB b u3) :
    EB (3 * b) (cubS c u1 u2 u3) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := MixFastSound.lv10 hc
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := MixFastSound.lv10 h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, rfl, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9⟩ := MixFastSound.lv10 h2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rfl, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := MixFastSound.lv10 h3
  intro f hf n
  have Bc0 : |c0.getD n 0| ≤ b := ec c0 (by simp) n
  have Bc1 : |c1.getD n 0| ≤ b := ec c1 (by simp) n
  have Bc2 : |c2.getD n 0| ≤ b := ec c2 (by simp) n
  have Bc3 : |c3.getD n 0| ≤ b := ec c3 (by simp) n
  have Bc4 : |c4.getD n 0| ≤ b := ec c4 (by simp) n
  have Bc5 : |c5.getD n 0| ≤ b := ec c5 (by simp) n
  have Bc6 : |c6.getD n 0| ≤ b := ec c6 (by simp) n
  have Bc7 : |c7.getD n 0| ≤ b := ec c7 (by simp) n
  have Bc8 : |c8.getD n 0| ≤ b := ec c8 (by simp) n
  have Bc9 : |c9.getD n 0| ≤ b := ec c9 (by simp) n
  have Ba0 : |a0.getD n 0| ≤ b := e1 a0 (by simp) n
  have Ba1 : |a1.getD n 0| ≤ b := e1 a1 (by simp) n
  have Ba2 : |a2.getD n 0| ≤ b := e1 a2 (by simp) n
  have Ba3 : |a3.getD n 0| ≤ b := e1 a3 (by simp) n
  have Ba4 : |a4.getD n 0| ≤ b := e1 a4 (by simp) n
  have Ba5 : |a5.getD n 0| ≤ b := e1 a5 (by simp) n
  have Ba6 : |a6.getD n 0| ≤ b := e1 a6 (by simp) n
  have Ba7 : |a7.getD n 0| ≤ b := e1 a7 (by simp) n
  have Ba8 : |a8.getD n 0| ≤ b := e1 a8 (by simp) n
  have Ba9 : |a9.getD n 0| ≤ b := e1 a9 (by simp) n
  have Bb0 : |b0.getD n 0| ≤ b := e2 b0 (by simp) n
  have Bb1 : |b1.getD n 0| ≤ b := e2 b1 (by simp) n
  have Bb2 : |b2.getD n 0| ≤ b := e2 b2 (by simp) n
  have Bb3 : |b3.getD n 0| ≤ b := e2 b3 (by simp) n
  have Bb4 : |b4.getD n 0| ≤ b := e2 b4 (by simp) n
  have Bb5 : |b5.getD n 0| ≤ b := e2 b5 (by simp) n
  have Bb6 : |b6.getD n 0| ≤ b := e2 b6 (by simp) n
  have Bb7 : |b7.getD n 0| ≤ b := e2 b7 (by simp) n
  have Bb8 : |b8.getD n 0| ≤ b := e2 b8 (by simp) n
  have Bb9 : |b9.getD n 0| ≤ b := e2 b9 (by simp) n
  have Bd0 : |d0.getD n 0| ≤ b := e3 d0 (by simp) n
  have Bd1 : |d1.getD n 0| ≤ b := e3 d1 (by simp) n
  have Bd2 : |d2.getD n 0| ≤ b := e3 d2 (by simp) n
  have Bd3 : |d3.getD n 0| ≤ b := e3 d3 (by simp) n
  have Bd4 : |d4.getD n 0| ≤ b := e3 d4 (by simp) n
  have Bd5 : |d5.getD n 0| ≤ b := e3 d5 (by simp) n
  have Bd6 : |d6.getD n 0| ≤ b := e3 d6 (by simp) n
  have Bd7 : |d7.getD n 0| ≤ b := e3 d7 (by simp) n
  have Bd8 : |d8.getD n 0| ≤ b := e3 d8 (by simp) n
  have Bd9 : |d9.getD n 0| ≤ b := e3 d9 (by simp) n
  simp only [cubS, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact g1 hb0 Bc0
  · exact g2 hb0 l1 k0 Bc1 Ba0
  · exact g2 hb0 l2 j0 Bc2 Bb0
  · exact g2 hb0 l3 i0 Bc3 Bd0
  · exact g2 hb0 l4 k1 Bc4 Ba1
  · exact g3 l5 k2 j1 Bc5 Ba2 Bb1
  · exact g3 l6 k3 i1 Bc6 Ba3 Bd1
  · exact g2 hb0 l7 j2 Bc7 Bb2
  · exact g3 l8 j3 i2 Bc8 Bb3 Bd2
  · exact g2 hb0 l9 i3 Bc9 Bd3
  · exact g1 hb0 Ba4
  · exact g2 hb0 k5 j4 Ba5 Bb4
  · exact g2 hb0 k6 i4 Ba6 Bd4
  · exact g2 hb0 k7 j5 Ba7 Bb5
  · exact g3 k8 j6 i5 Ba8 Bb6 Bd5
  · exact g2 hb0 k9 i6 Ba9 Bd6
  · exact g1 hb0 Bb7
  · exact g2 hb0 j8 i7 Bb8 Bd7
  · exact g2 hb0 j9 i8 Bb9 Bd8
  · exact g1 hb0 Bd9

/-! ## 6. `Pack2.fastPoly = MixFast.fastPoly`, and the soundness of `Pack2.mixOk` -/

section Final

open PackLean.Formal.TetFar (WF VV c0r betar nx ny)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.PolyLP (M3 mv)
open PackLean.Formal.QuadSem (qEval)
open PackLean.Formal.PolySem5 (pEval5 WF5 lbFold_le)
open PackLean.Formal.PolySemG (BracketG maskOf)
open PackLean.Formal.TetReduction (Low)
open PackLean.RD2.TetMixBox (sR sN nval pdir faceSlots topSlot sN_abs)
open PackLean.RD2.TetMix (dualMix slotW slotOk slotOk_spec low_of_mix)

variable {P : Prob} (hwf : WF P) (B : ℕ) (nb : NBox) (rb : RBox) (qa : ℕ) (sl : List (List (ℕ × List ℤ)))

/-- The bound `β` of the entries of the `T k e`. -/
def beta0 : ℤ := (amax (Nq P rb qa) : ℤ) * ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2))) : ℕ) : ℤ)
  + 12 * ((nM (pairs P nb rb sl) : ℤ) * (nW (pairs P nb rb sl) : ℤ))

theorem pairs_len : (pairs P nb rb sl).length = 12 := by simp [pairs]

include hwf

theorem T_lv : ∀ k < 6, ∀ e < 3, LV P.ps 10 (T P nb rb qa sl k e) := fun k hk e he =>
  (MixFastSound.T_val P nb rb qa sl (MixFastSound.pairsOk hwf sl) (MixFastSound.lenG hwf)
    (MixFastSound.lenN hwf qa) (MixFastSound.hz hwf) (fun _ => 0) k hk e he).1

theorem T_bnd : ∀ k < 6, ∀ e < 3, EB (beta0 (P := P) nb rb qa sl) (T P nb rb qa sl k e) := by
  intro k hk e he
  have hok := MixFastSound.pairsOk (nb := nb) (rb := rb) hwf sl
  have hG := MixFastSound.lenG (nb := nb) hwf
  have hN := MixFastSound.lenN (rb := rb) hwf qa
  have hz := MixFastSound.hz hwf
  have hGb : ∀ i, |(G P nb e).getD i 0|
      ≤ ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2))) : ℕ) : ℤ) := by
    apply getD_le
    intro z hz
    refine le_trans (amax_ge hz) ?_
    interval_cases e
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hNb : ∀ z ∈ Nq P rb qa, |z| ≤ (amax (Nq P rb qa) : ℤ) := by
    intro z hz; rw [Int.abs_eq_natAbs]; exact_mod_cast amax_ge hz
  have h0 : 0 ≤ (amax (Nq P rb qa) : ℤ)
      * ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2))) : ℕ) : ℤ) := by positivity
  have hA : LV P.ps 10 (if k = 0 then qF (G P nb e) (Nq P rb qa) else List.replicate 10 (fzero P.nb)) := by
    split_ifs
    · have := lv_qF (hG e he) (Nq P rb qa); rwa [hN] at this
    · exact ⟨by simp, fun a ha => by rw [List.eq_of_mem_replicate ha]; exact hz⟩
  have hE : EB ((amax (Nq P rb qa) : ℤ)
      * ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2))) : ℕ) : ℤ))
      (if k = 0 then qF (G P nb e) (Nq P rb qa) else List.replicate 10 (fzero P.nb)) := by
    split_ifs
    · exact eb_qF hGb hNb
    · intro f hf i
      rw [List.eq_of_mem_replicate hf]
      have : (fzero P.nb).getD i 0 = 0 := by
        simp [fzero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
      rw [this, abs_zero]; exact h0
  have := T_eb (ps := P.ps) k e (bw := (nW (pairs P nb rb sl) : ℤ)) (bm := (nM (pairs P nb rb sl) : ℤ))
    (pairs P nb rb sl) _ _ hA hE (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hok p hp
      refine ⟨h1 k hk, by interval_cases e <;> assumption, fun i => ?_, fun z hz => ?_⟩
      · have hl := pairs_six hwf nb rb sl p hp
        have hm : nth p.1 k [] ∈ p.1 := by
          simp only [nth]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact getD_le (nW_ge hp hm) i
      · rw [Int.abs_eq_natAbs]; exact_mod_cast nM_ge hp e z hz)
  rw [pairs_len] at this
  simp only [T]
  refine eb_mono this (le_of_eq ?_)
  simp only [beta0]
  push_cast
  ring

omit hwf in
theorem beta0_nonneg : 0 ≤ beta0 (P := P) nb rb qa sl := by
  simp only [beta0]; positivity

theorem lv_len {n : ℕ} {C : List FE} (h : LV P.ps n C) : ∀ c ∈ C, c.length = P.nb :=
  fun c hc => (h.2 c hc).trans hwf.nb.symm

omit hwf in
theorem lt_of_eb {b : ℤ} {C : List FE} (h : EB b C) (hb : b < ((2 ^ (B - 1) : ℕ) : ℤ)) :
    ∀ c ∈ C, ∀ i, |c.getD i 0| < ((2 ^ (B - 1) : ℕ) : ℤ) := fun c hc i => lt_of_le_of_lt (h c hc i) hb

/-- **The packed polynomial is the dense one** (when `bndOk` holds). -/
theorem pack_eq (hB : 1 ≤ B) (hbnd : bndOk B P nb rb qa sl = true) :
    Pack2.fastPoly B P nb rb qa sl = MixFast.fastPoly P nb rb qa sl := by
  have hL := T_lv hwf nb rb qa sl
  have hE := T_bnd hwf nb rb qa sl
  have hb0 := beta0_nonneg (P := P) nb rb qa sl
  have hbig : 6 * beta0 (P := P) nb rb qa sl < ((2 ^ (B - 1) : ℕ) : ℤ) := by
    simp only [bndOk, decide_eq_true_eq, pairs_len] at hbnd
    have h8 : (((8 * (max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2))) * amax (Nq P rb qa)
        + 12 * (nW (pairs P nb rb sl) * nM (pairs P nb rb sl)))) : ℕ) : ℤ) < ((2 ^ (B - 1) : ℕ) : ℤ) := by
      exact_mod_cast hbnd
    have hm : (0 : ℤ) ≤ (amax (Nq P rb qa) : ℤ)
        * ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2))) : ℕ) : ℤ)
        + 12 * ((nM (pairs P nb rb sl) : ℤ) * (nW (pairs P nb rb sl) : ℤ)) := by positivity
    simp only [beta0]
    push_cast at h8 hm ⊢
    nlinarith
  have hb1 : beta0 (P := P) nb rb qa sl ≤ 2 * beta0 (P := P) nb rb qa sl := by linarith
  have h2 : ∀ k < 6, ∀ e < 3, EB (2 * beta0 (P := P) nb rb qa sl) (T P nb rb qa sl k e) :=
    fun k hk e he => eb_mono (hE k hk e he) hb1
  have v2 : ∀ k₁ < 6, ∀ e₁ < 3, ∀ k₂ < 6, ∀ e₂ < 3,
      LV P.ps 10 (vadd (T P nb rb qa sl k₁ e₁) (T P nb rb qa sl k₂ e₂)) ∧
      EB (2 * beta0 (P := P) nb rb qa sl) (vadd (T P nb rb qa sl k₁ e₁) (T P nb rb qa sl k₂ e₂)) := by
    intro k₁ hk₁ e₁ he₁ k₂ hk₂ e₂ he₂
    refine ⟨lv_vadd (hL _ hk₁ _ he₁) (hL _ hk₂ _ he₂), ?_⟩
    have := eb_vadd ((hL _ hk₁ _ he₁).1.trans (hL _ hk₂ _ he₂).1.symm) (hL _ hk₁ _ he₁).2
      (hL _ hk₂ _ he₂).2 (hE _ hk₁ _ he₁) (hE _ hk₂ _ he₂)
    exact eb_mono this (by linarith)
  have hlt : 3 * (2 * beta0 (P := P) nb rb qa sl) < ((2 ^ (B - 1) : ℕ) : ℤ) := by linarith
  have hlt1 : beta0 (P := P) nb rb qa sl < ((2 ^ (B - 1) : ℕ) : ℤ) := by linarith
  have hlt2 : 2 * beta0 (P := P) nb rb qa sl < ((2 ^ (B - 1) : ℕ) : ℤ) := by linarith
  have c1 := eb_cubS (by linarith) (hL 0 (by norm_num) 0 (by norm_num)) (hL 3 (by norm_num) 0 (by norm_num))
    (hL 4 (by norm_num) 0 (by norm_num)) (hL 5 (by norm_num) 0 (by norm_num))
    (h2 0 (by norm_num) 0 (by norm_num)) (h2 3 (by norm_num) 0 (by norm_num))
    (h2 4 (by norm_num) 0 (by norm_num)) (h2 5 (by norm_num) 0 (by norm_num))
  have w1 := v2 0 (by norm_num) 1 (by norm_num) 1 (by norm_num) 0 (by norm_num)
  have c2 := eb_cubS (by linarith) w1.1 (hL 3 (by norm_num) 1 (by norm_num))
    (hL 4 (by norm_num) 1 (by norm_num)) (hL 5 (by norm_num) 1 (by norm_num))
    w1.2 (h2 3 (by norm_num) 1 (by norm_num)) (h2 4 (by norm_num) 1 (by norm_num)) (h2 5 (by norm_num) 1 (by norm_num))
  have w2 := v2 0 (by norm_num) 2 (by norm_num) 2 (by norm_num) 0 (by norm_num)
  have c3 := eb_cubS (by linarith) w2.1 (hL 3 (by norm_num) 2 (by norm_num))
    (hL 4 (by norm_num) 2 (by norm_num)) (hL 5 (by norm_num) 2 (by norm_num))
    w2.2 (h2 3 (by norm_num) 2 (by norm_num)) (h2 4 (by norm_num) 2 (by norm_num)) (h2 5 (by norm_num) 2 (by norm_num))
  have w3 := v2 1 (by norm_num) 2 (by norm_num) 2 (by norm_num) 1 (by norm_num)
  have l1 := lv_cubS (hL 0 (by norm_num) 0 (by norm_num)) (hL 3 (by norm_num) 0 (by norm_num))
    (hL 4 (by norm_num) 0 (by norm_num)) (hL 5 (by norm_num) 0 (by norm_num))
  have l2 := lv_cubS w1.1 (hL 3 (by norm_num) 1 (by norm_num)) (hL 4 (by norm_num) 1 (by norm_num))
    (hL 5 (by norm_num) 1 (by norm_num))
  have l3 := lv_cubS w2.1 (hL 3 (by norm_num) 2 (by norm_num)) (hL 4 (by norm_num) 2 (by norm_num))
    (hL 5 (by norm_num) 2 (by norm_num))
  simp only [Pack2.fastPoly, allT_eq hwf, L18]
  rw [iadd_pk B (hL 0 (by norm_num) 1 (by norm_num)) (hL 1 (by norm_num) 0 (by norm_num)),
    iadd_pk B (hL 0 (by norm_num) 2 (by norm_num)) (hL 2 (by norm_num) 0 (by norm_num)),
    iadd_pk B (hL 1 (by norm_num) 2 (by norm_num)) (hL 2 (by norm_num) 1 (by norm_num)),
    cub_pk B hwf.nb (hL 0 (by norm_num) 0 (by norm_num)) (hL 3 (by norm_num) 0 (by norm_num))
      (hL 4 (by norm_num) 0 (by norm_num)) (hL 5 (by norm_num) 0 (by norm_num)),
    cub_pk B hwf.nb w1.1 (hL 3 (by norm_num) 1 (by norm_num)) (hL 4 (by norm_num) 1 (by norm_num))
      (hL 5 (by norm_num) 1 (by norm_num)),
    cub_pk B hwf.nb w2.1 (hL 3 (by norm_num) 2 (by norm_num)) (hL 4 (by norm_num) 2 (by norm_num))
      (hL 5 (by norm_num) 2 (by norm_num)),
    blk_dec20 B hB l1.1 (lv_len hwf l1) (lt_of_eb B c1 (by linarith)),
    blk_dec20 B hB l2.1 (lv_len hwf l2) (lt_of_eb B c2 hlt),
    blk_dec20 B hB l3.1 (lv_len hwf l3) (lt_of_eb B c3 hlt),
    blk_dec10 B hB (hL 1 (by norm_num) 1 (by norm_num)).1 (lv_len hwf (hL 1 (by norm_num) 1 (by norm_num)))
      (lt_of_eb B (hE 1 (by norm_num) 1 (by norm_num)) hlt1),
    blk_dec10 B hB w3.1.1 (lv_len hwf w3.1) (lt_of_eb B w3.2 hlt2),
    blk_dec10 B hB (hL 2 (by norm_num) 2 (by norm_num)).1 (lv_len hwf (hL 2 (by norm_num) 2 (by norm_num)))
      (lt_of_eb B (hE 2 (by norm_num) 2 (by norm_num)) hlt1)]
  rfl

variable {nb rb} {x : Fin 5 → ℝ} {R : M3} {Nv : ℝ}
  (hR : ∀ i j : Fin 3, qEval (nth (rotQ (rboxQ P.rden rb)).1 (3 * i.val + j.val) []) (sR x) = Nv * R i j)
  (hN : qEval (rotQ (rboxQ P.rden rb)).2 (sR x) = Nv)

include hR hN in
/-- **Soundness of the packed check** (the form of `TetMixBox.mix_accept_low`): `Pack2.mixOk` and
`μ ≥ p · b_f` give `TetReduction.Low` at the point `x` of the box. -/
theorem pack_accept_low (hB : 1 ≤ B) {K : ℝ} (hb : BracketG P.sqb (maskOf P.ps) K) (hK : 0 < K)
    (hkd : 0 < nb.kden) {qa : ℕ} {sl : List (List (ℕ × List ℤ))} (hok : Pack2.mixOk B P nb rb qa sl = true)
    (hx : ∀ i, |x i| ≤ 1) (hNv : 0 < Nv) (hμ : ∀ f, dot (pdir P nb x) (bT f) ≤ dot (pdir P nb x) (bT 2)) :
    Low (VV P) P.verts.length (c0r P) (pdir P nb x) R
      ((nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden)) := by
  simp only [Pack2.mixOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hq, h0⟩, h1⟩, h2⟩, h3⟩, hnv⟩, hbnd⟩, hA⟩ := hok
  have hacc : (nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden)
      ≤ dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
          (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x)) := by
    have he := MixFastSound.fast_val hwf hR hN hkd hq sl
    have hL := lbFold_le hb he.1 x hx
    have hA' : 0 ≤ MixFast.mixLbFast P nb rb qa sl := by
      simp only [Pack2.mixLb, pack_eq hwf B nb rb qa sl hB hbnd] at hA
      exact hA
    have h0' : (0 : ℝ) ≤ (MixFast.mixLbFast P nb rb qa sl : ℝ) := by exact_mod_cast hA'
    have h3' := le_trans h0' hL
    rw [he.2] at h3'
    generalize dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
      (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x)) = D at h3' ⊢
    generalize (nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden) = κ at h3' ⊢
    have hpos : 0 < K * (4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv) := by
      have := hwf.c0d; have := hwf.bd; have := hwf.dv
      have : (0 : ℝ) < P.nden := by exact_mod_cast hwf.nden
      have : (0 : ℝ) < qa := by exact_mod_cast hq
      have : (0 : ℝ) < nb.kden := by exact_mod_cast hkd
      positivity
    have h4 : 0 ≤ K * (4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv) * (D - κ) := by
      rw [mul_assoc]; exact h3'
    have := (mul_nonneg_iff_of_pos_left hpos).1 h4
    linarith
  have hs := sN_abs hx
  have htop : slotOk 5 qa P.verts.length (topSlot qa) = true := by
    simp [slotOk, topSlot, hnv, Finset.sum_range_succ]
    intro i hi
    interval_cases i <;> rfl
  refine low_of_mix (slotOk_spec hq h0 hs) (fun f => ?_) hμ hacc
  fin_cases f
  · exact slotOk_spec hq h1 hs
  · exact slotOk_spec hq h2 hs
  · exact slotOk_spec hq htop hs
  · exact slotOk_spec hq h3 hs

/-! ## 7. To the `R` box coordinates of `TetCover.box_low` (RD2g minor 2) -/

omit hwf in
theorem sR_mk (sx sy : ℝ) (s : Fin 3 → ℝ) : sR ![sx, sy, s 0, s 1, s 2] = s := by
  funext i; fin_cases i <;> rfl

omit hwf in
theorem x_abs {sx sy : ℝ} {s : Fin 3 → ℝ} (hsx : |sx| ≤ 1) (hsy : |sy| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    ∀ i, |(![sx, sy, s 0, s 1, s 2] : Fin 5 → ℝ) i| ≤ 1 := by
  intro i; fin_cases i <;> simp [hsx, hsy, hs]

omit hwf in
theorem pdir_mk (sx sy : ℝ) (s : Fin 3 → ℝ) :
    pdir P nb ![sx, sy, s 0, s 1, s 2] = !₂[nx nb sx / P.nden, ny nb sy / P.nden, 1] := rfl

end Final

end PackLean.RD2.MixPackSound

/-! The axioms (expected: `propext`, `Classical.choice`, `Quot.sound`). -/
#print axioms PackLean.RD2.MixPackSound.pack_eq
#print axioms PackLean.RD2.MixPackSound.pack_accept_low
#print axioms PackLean.RD2.MixFastSound.fast_val
