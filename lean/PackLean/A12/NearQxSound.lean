import PackLean.A12.NearQxRun
import PackLean.A12.CandAt
import PackLean.Formal.LocalQMain

/-!
# A12 F8 (part 3): soundness of the near region around the exact centre

Design: `plan/A12_design.md` §5 F8 and §16.

* `lbNonneg_spec`, `lbPosX_spec`: the two box tests give `0 ≤` / `0 <` of the polynomial at every point of the
  seven-variable box.
* `xrun_cover`: the box tree of one face covers its root (as `LocalQ.qrun_cover`).
* `leafX`: what a leaf certifies at the point `(q, s, ρ, a)`.
-/

namespace PackLean.A12.NearX

open PackLean.D28 (FE Mono Poly padd psmulZ pmul nth fzero fone)
open PackLean.D16 (Prob Cand LBox lsplit faceList candPolys rotPoly candOk)
open PackLean.Formal.PolySemG (BracketG maskOf pEval lift)
open PackLean.Formal.PolySemN (pEvalN WFN all_zipWith)
open PackLean.Formal.LocalG (InL lsplit_cover)

noncomputable section

/-! ## The box tests -/

theorem lbNonneg_spec {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
    {X : NearC} (hD : 0 < X.D) {H : Poly} (hH : WFN 7 ps H) {lo hi : List ℤ}
    (hlo : lo.length = 7) (hhi : hi.length = 7)
    (hbox : ∀ k : Fin 7, nth lo k 0 ≤ nth hi k 0 ∧ (nth hi k 0 - nth lo k 0) % 2 = 0)
    (h : lbNonneg sqb X H lo hi = true)
    (z : Fin 7 → ℝ) (hzb : ∀ k : Fin 7, ((nth lo k 0 : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((nth hi k 0 : ℤ) : ℝ)) :
    0 ≤ pEvalN 7 ps H (fun k => z k / X.D) := by
  unfold lbNonneg at h
  rcases hv : lb7 sqb X.D X.dmax H lo hi with _ | v
  · rw [hv] at h; simp at h
  · rw [hv] at h
    have hv0 : (0 : ℝ) ≤ v := by exact_mod_cast (of_decide_eq_true h)
    have h1 := lb7_spec hb hD hH hlo hhi hbox hv z hzb
    have hDp : (0 : ℝ) < (X.D : ℝ) ^ X.dmax := by positivity
    have h3 : 0 ≤ K * ((X.D : ℝ) ^ X.dmax * pEvalN 7 ps H (fun k => z k / X.D)) := hv0.trans h1
    have h4 : 0 ≤ (X.D : ℝ) ^ X.dmax * pEvalN 7 ps H (fun k => z k / X.D) :=
      (mul_nonneg_iff_of_pos_left hK).1 h3
    exact (mul_nonneg_iff_of_pos_left hDp).1 h4

theorem lbPosX_spec {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
    {X : NearC} (hD : 0 < X.D) {H : Poly} (hH : WFN 7 ps H) {lo hi : List ℤ}
    (hlo : lo.length = 7) (hhi : hi.length = 7)
    (hbox : ∀ k : Fin 7, nth lo k 0 ≤ nth hi k 0 ∧ (nth hi k 0 - nth lo k 0) % 2 = 0)
    (h : lbPosX sqb X H lo hi = true)
    (z : Fin 7 → ℝ) (hzb : ∀ k : Fin 7, ((nth lo k 0 : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((nth hi k 0 : ℤ) : ℝ)) :
    0 < pEvalN 7 ps H (fun k => z k / X.D) := by
  unfold lbPosX at h
  rcases hv : lb7 sqb X.D X.dmax H lo hi with _ | v
  · rw [hv] at h; simp at h
  · rw [hv] at h
    have hv0 : (0 : ℝ) < v := by exact_mod_cast (of_decide_eq_true h)
    have h1 := lb7_spec hb hD hH hlo hhi hbox hv z hzb
    have hDp : (0 : ℝ) < (X.D : ℝ) ^ X.dmax := by positivity
    have h3 : 0 < K * ((X.D : ℝ) ^ X.dmax * pEvalN 7 ps H (fun k => z k / X.D)) := hv0.trans_le h1
    have h4 : 0 < (X.D : ℝ) ^ X.dmax * pEvalN 7 ps H (fun k => z k / X.D) := pos_of_mul_pos_right h3 hK.le
    exact pos_of_mul_pos_right h4 hDp.le

/-! ## The tree of one face -/

def XGood (P : Prob) (X : NearC) (ez : List Bool) (cf : List (Poly × List Poly)) (b : LBox) : Prop :=
  boxWfX b = true ∧ ∃ ws, leafOkX P X ez cf b ws = true

theorem xstep_ok_false (P : Prob) (X : NearC) (ez : List Bool) (cf : List (Poly × List Poly)) (s : XState)
    (t : XTok) (h : s.ok = false) : (xstep P X ez cf s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [xstep, hst, h]

theorem xfoldl_ok_false (P : Prob) (X : NearC) (ez : List Bool) (cf : List (Poly × List Poly)) :
    ∀ (toks : List XTok) (s : XState), s.ok = false → (toks.foldl (xstep P X ez cf) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (xstep_ok_false P X ez cf s t h)

theorem xrun_cover (P : Prob) (X : NearC) (ez : List Bool) (cf : List (Poly × List Poly)) :
    ∀ (toks : List XTok) (s : XState), (toks.foldl (xstep P X ez cf) s).ok = true →
      (toks.foldl (xstep P X ez cf) s).stack = [] →
      ∀ z, (∃ B ∈ s.stack, InL B z) → ∃ B, XGood P X ez cf B ∧ InL B z := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst z ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst z ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (xstep P X ez cf s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [xfoldl_ok_false P X ez cf toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · cases t with
        | split =>
          have hs' : (xstep P X ez cf s .split).stack = (lsplit B).1 :: (lsplit B).2 :: rest := by
            simp [xstep, hs]
          refine ih _ hok hst z ?_
          rw [hs']
          rcases lsplit_cover B z hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        | leaf ws =>
          simp only [xstep, hs, Bool.and_eq_true] at hok'
          obtain ⟨⟨_, hw⟩, hl⟩ := hok'
          exact ⟨B, ⟨hw, ws, hl⟩, hz⟩
      · have hsub : ∀ C ∈ rest, C ∈ (xstep P X ez cf s t).stack := by
          intro C hC; cases t <;> simp [xstep, hs, hC]
        exact ih _ hok hst z ⟨B, hsub B hBr, hz⟩

/-! ## The candidate polynomials and their values -/

open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
  PackLean.Formal.LocalG PackLean.Formal.LocalW

/-- Rotation entries and `N` at `x`. -/
def eX (P : Prob) (x : Fin 3 → ℝ) : ℕ → ℝ := fun t => pEval P.ps (nth (rotPoly P.ps P.nb).1 t []) x
def NX (P : Prob) (x : Fin 3 → ℝ) : ℝ := pEval P.ps (rotPoly P.ps P.nb).2 x

theorem rot_wf {P : Prob} (hwf : WF P) :
    (∀ p ∈ (rotPoly P.ps P.nb).1, PolySemG.WF P.ps p) ∧ PolySemG.WF P.ps (rotPoly P.ps P.nb).2 := by
  obtain ⟨h1, h2, _, _⟩ := rotPoly_spec P.ps (fun _ => 0)
  rw [hwf.nb]; exact ⟨h1, h2⟩

theorem wf_withSB {P : Prob} (hwf : WF P) {q : PackLean.D28.QF} (hq : Len P.ps q.num) : WF (withSB P q) :=
  { hwf with sstar := hq }

theorem len_fzero' {P : Prob} (hwf : WF P) : Len P.ps (fzero P.nb) := by
  simp [Len, fzero, hwf.nb]

theorem len_fone' {P : Prob} (hwf : WF P) : Len P.ps (fone P.nb) := by
  simp only [Len, fone, List.length_cons, List.length_replicate, hwf.nb]
  have : 1 ≤ 2 ^ P.ps.length := Nat.one_le_two_pow
  omega

theorem fval_fone' {P : Prob} (hwf : WF P) : fval P.ps (fone P.nb) = 1 := by
  rw [hwf.nb]
  have : fone (2 ^ P.ps.length) = PackLean.D28.fofInt (2 ^ P.ps.length) 1 := rfl
  rw [this, fval_fofInt]; simp

theorem withSB_eq (P : Prob) (q : PackLean.D28.QF) : withSB P q = withS P q := rfl

theorem F0P_eq (P : Prob) (c : Cand) : F0P P c =
    FP (withS P ⟨fzero P.nb, 1⟩) c (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 := by
  unfold F0P; rw [withSB_eq, candPolys_eq]
theorem F1P_eq (P : Prob) (c : Cand) : F1P P c =
    FP (withS P ⟨fone P.nb, 1⟩) c (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 := by
  unfold F1P; rw [withSB_eq, candPolys_eq]

/-- **Values of the three polynomials of a candidate** at `x`. -/
theorem cand_vals {P : Prob} (hwf : WF P) (hd : Dens P) {c : Cand} (hm : ∀ v ∈ c.minv, LenV P.ps v)
    (x : Fin 3 → ℝ) :
    (PolySemG.WF P.ps (F0P P c) ∧ pEval P.ps (F0P P c) x = F0V P c (eX P x) (NX P x)) ∧
    (PolySemG.WF P.ps (GP P c) ∧ pEval P.ps (GP P c) x = GV P c (eX P x) (NX P x)) ∧
    AP P c = (List.range 3).map (AIP P c (rotPoly P.ps P.nb).1) ∧
    ∀ j, PolySemG.WF P.ps (AIP P c (rotPoly P.ps P.nb).1 j) ∧
      pEval P.ps (AIP P c (rotPoly P.ps P.nb).1 j) x = AV P c (eX P x) j := by
  obtain ⟨hR, hN⟩ := rot_wf hwf
  have w0 : WF (withS P ⟨fzero P.nb, 1⟩) := wf_withSB hwf (q := ⟨fzero P.nb, 1⟩) (len_fzero' hwf)
  have w1 : WF (withS P ⟨fone P.nb, 1⟩) := wf_withSB hwf (q := ⟨fone P.nb, 1⟩) (len_fone' hwf)
  obtain ⟨e0, _⟩ := cand_eval (P := withS P ⟨fzero P.nb, 1⟩) w0 hm hR hN x
  obtain ⟨e1, _⟩ := cand_eval (P := withS P ⟨fone P.nb, 1⟩) w1 hm hR hN x
  obtain ⟨_, eA⟩ := cand_eval (P := P) hwf hm hR hN x
  have sp := candPolys_val_split hd c (eX P x) (NX P x)
  have hF0 : pEval P.ps (F0P P c) x = F0V P c (eX P x) (NX P x) := by
    rw [F0P_eq, ← sp.1]; exact e0.2
  have hF1 : pEval P.ps (F1P P c) x = F0V P c (eX P x) (NX P x) - GV P c (eX P x) (NX P x) := by
    have := sp.2; rw [fval_fone' hwf, one_mul] at this
    rw [F1P_eq, ← this]; exact e1.2
  have f0w : PolySemG.WF P.ps (F0P P c) := by rw [F0P_eq]; exact e0.1
  have f1w : PolySemG.WF P.ps (F1P P c) := by rw [F1P_eq]; exact e1.1
  refine ⟨⟨f0w, hF0⟩, ⟨PolySemG.padd_WF f0w (PolySemG.psmulZ_WF _ f1w), ?_⟩, rfl, fun j => eA j⟩
  rw [GP, PolySemG.pEval_padd x f0w (PolySemG.psmulZ_WF _ f1w), PolySemG.pEval_psmulZ, hF0, hF1]
  push_cast; ring

/-! ## The seven-variable polynomials -/

theorem shiftQV_spec' {ps : List ℕ} {nb : ℕ} (hnb : nb = 2 ^ ps.length) {p : Poly}
    (hp : PolySemG.WF ps p) (z : Fin 7 → ℝ) :
    WFN 7 ps (shiftQV ps nb p) ∧ pEvalN 7 ps (shiftQV ps nb p) z = pEval ps p (qpv z) := by
  subst hnb; exact shiftQV_spec hp z

theorem phi7_val {P : Prob} (hwf : WF P) (hd : Dens P) {c : Cand} (hm : ∀ v ∈ c.minv, LenV P.ps v)
    (w : Fin 7 → ℝ) :
    WFN 7 P.ps (phi7 P c) ∧
      pEvalN 7 P.ps (phi7 P c) w = pEval P.ps (F0P P c) (qpv w) - w 3 * pEval P.ps (GP P c) (qpv w) := by
  obtain ⟨⟨f0w, _⟩, ⟨gw, _⟩, _, _⟩ := cand_vals hwf hd hm (qpv w)
  obtain ⟨a1, a2⟩ := shiftQV_spec' hwf.nb f0w w
  obtain ⟨b1, b2⟩ := shiftQV_spec' hwf.nb gw w
  have hv : WFN 7 P.ps (v7 P.nb 3) ∧ pEvalN 7 P.ps (v7 P.nb 3) w = w 3 := by
    rw [hwf.nb]; exact v7_spec 3 (by norm_num) w
  obtain ⟨m1, m2⟩ := PackLean.Formal.PolySemN.pmul_spec w hv.1 b1
  have s1 := PackLean.Formal.PolySemN.psmulZ_WF (-1) m1
  refine ⟨PackLean.Formal.PolySemN.padd_WF a1 s1, ?_⟩
  rw [phi7, PackLean.Formal.PolySemN.pEvalN_padd w a1 s1, PackLean.Formal.PolySemN.pEvalN_psmulZ, m2,
    hv.2, a2, b2]
  push_cast; ring

theorem A7_val {P : Prob} (hwf : WF P) (hd : Dens P) {c : Cand} (hm : ∀ v ∈ c.minv, LenV P.ps v)
    (w : Fin 7 → ℝ) (j : ℕ) :
    WFN 7 P.ps (shiftQV P.ps P.nb (AIP P c (rotPoly P.ps P.nb).1 j)) ∧
      pEvalN 7 P.ps (shiftQV P.ps P.nb (AIP P c (rotPoly P.ps P.nb).1 j)) w = AV P c (eX P (qpv w)) j := by
  obtain ⟨_, _, _, hA⟩ := cand_vals hwf hd hm (qpv w)
  obtain ⟨a1, a2⟩ := shiftQV_spec' hwf.nb (hA j).1 w
  exact ⟨a1, a2.trans (hA j).2⟩

/-! ## Boxes and points of seven variables -/

theorem nth_app_lt {l1 l2 : List ℤ} (h : l1.length = 4) {k : ℕ} (hk : k < 4) (d : ℤ) :
    nth (l1 ++ l2) k d = nth l1 k d := by
  unfold nth; rw [List.getD_append _ _ _ _ (by omega)]

theorem nth_app_ge {l1 l2 : List ℤ} (h : l1.length = 4) {k : ℕ} (hk : 4 ≤ k) (d : ℤ) :
    nth (l1 ++ l2) k d = nth l2 (k - 4) d := by
  unfold nth; rw [List.getD_append_right _ _ _ _ (by omega), h]

theorem qbox_facts {X : NearC} (hq : qboxOk X = true) :
    X.qlo.length = 4 ∧ X.qhi.length = 4 ∧
      ∀ k : Fin 4, nth X.qlo k 0 ≤ nth X.qhi k 0 ∧ (nth X.qhi k 0 - nth X.qlo k 0) % 2 = 0 := by
  simp only [qboxOk, Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨⟨hl, hh⟩, hz⟩ := hq
  refine ⟨hl, hh, fun k => ?_⟩
  have := all_zipWith (n := 4) hl hh hz k
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem box_facts {B : LBox} (hb : boxWfX B = true) :
    B.lo.length = 3 ∧ B.hi.length = 3 ∧
      ∀ k : Fin 3, nth B.lo k 0 ≤ nth B.hi k 0 ∧ (nth B.hi k 0 - nth B.lo k 0) % 2 = 0 := by
  simp only [boxWfX, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨hl, hh⟩, hz⟩ := hb
  refine ⟨hl, hh, fun k => ?_⟩
  have := all_zipWith (n := 3) hl hh hz k
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1.le, this.2⟩

theorem box7_facts {X : NearC} (hq : qboxOk X = true) {B : LBox} (hb : boxWfX B = true) :
    (X.qlo ++ B.lo).length = 7 ∧ (X.qhi ++ B.hi).length = 7 ∧
      ∀ k : Fin 7, nth (X.qlo ++ B.lo) k 0 ≤ nth (X.qhi ++ B.hi) k 0 ∧
        (nth (X.qhi ++ B.hi) k 0 - nth (X.qlo ++ B.lo) k 0) % 2 = 0 := by
  obtain ⟨ql, qh, qk⟩ := qbox_facts hq
  obtain ⟨bl, bh, bk⟩ := box_facts hb
  refine ⟨by simp [ql, bl], by simp [qh, bh], fun k => ?_⟩
  rcases lt_or_ge k.val 4 with h | h
  · rw [nth_app_lt ql h, nth_app_lt qh h]; exact qk ⟨k.val, h⟩
  · rw [nth_app_ge ql h, nth_app_ge qh h]; exact bk ⟨k.val - 4, by omega⟩

theorem pt7 {X : NearC} (hq : qboxOk X = true) {B : LBox} (a : Fin 4 → ℝ)
    (ha : ∀ k : Fin 4, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ a k ∧ a k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    {z : Fin 3 → ℝ} (hz : InL B z) :
    ∀ k : Fin 7, ((nth (X.qlo ++ B.lo) k 0 : ℤ) : ℝ) ≤ (![a 0, a 1, a 2, a 3, z 0, z 1, z 2] : Fin 7 → ℝ) k ∧
      (![a 0, a 1, a 2, a 3, z 0, z 1, z 2] : Fin 7 → ℝ) k ≤ ((nth (X.qhi ++ B.hi) k 0 : ℤ) : ℝ) := by
  obtain ⟨ql, qh, _⟩ := qbox_facts hq
  intro k
  fin_cases k
  · simpa [nth_app_lt ql, nth_app_lt qh] using ha 0
  · simpa [nth_app_lt ql, nth_app_lt qh] using ha 1
  · simpa [nth_app_lt ql, nth_app_lt qh] using ha 2
  · simpa [nth_app_lt ql, nth_app_lt qh] using ha 3
  · simpa [nth_app_ge ql, nth_app_ge qh] using hz 0
  · simpa [nth_app_ge ql, nth_app_ge qh] using hz 1
  · simpa [nth_app_ge ql, nth_app_ge qh] using hz 2

theorem sum_map_pos {ι : Type*} (l : List ι) (f : ι → ℝ) (h0 : ∀ i ∈ l, 0 ≤ f i) {i : ι} (hi : i ∈ l)
    (hp : 0 < f i) : 0 < (l.map f).sum := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    have hl : 0 ≤ (l.map f).sum := List.sum_nonneg (fun x hx => by
      rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; exact h0 j (List.mem_cons_of_mem _ hj))
    rcases List.mem_cons.1 hi with rfl | hi'
    · linarith
    · have := ih (fun j hj => h0 j (List.mem_cons_of_mem _ hj)) hi'
      linarith [h0 a (List.mem_cons_self)]

theorem nearRunX_unpack {P : Prob} {X : NearC} {cands : List Cand} {ez : List Bool} {faces : List (List XTok)}
    (h : nearRunX P X cands ez faces = true) :
    0 < X.D ∧ 0 < X.r1 ∧ qboxOk X = true ∧ (∀ c ∈ cands, candOk P c = true) ∧ faces.length = 6 ∧
      ∀ x ∈ List.zip faceList faces, (runX P X cands ez x).ok = true ∧ (runX P X cands ez x).stack = [] := by
  simp only [nearRunX, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hD, hr⟩, hq⟩, hc⟩, hf⟩, hall⟩ := h
  exact ⟨hD, hr, hq, hc, hf, fun x hx => ⟨(hall x hx).1, List.isEmpty_iff.1 (hall x hx).2⟩⟩

/-! ## The near region -/

/-- The default candidate. -/
def cd0 : Cand := ⟨[], [], [], 0⟩

theorem GV_facts {P : Prob} (hd : Dens P) {c : Cand} {e : ℕ → ℝ} {Nv : ℝ} (hN : 0 < Nv)
    (hA : ∀ j < 3, 0 ≤ AV P c e j) :
    0 ≤ GV P c e Nv ∧ ((∃ j < 3, 0 < AV P c e j) → 0 < GV P c e Nv) := by
  have hsA : sAV P c e = AV P c e 0 + AV P c e 1 + AV P c e 2 := by simp [sAV, List.range_succ]; ring
  have a0 := hA 0 (by norm_num)
  have a1 := hA 1 (by norm_num)
  have a2 := hA 2 (by norm_num)
  have hk : (0 : ℝ) < (P.d0.den : ℝ) * P.dn * P.dv := by
    have := hd.d0; have := hd.dn; have := hd.dv; positivity
  have hGV : GV P c e Nv = ((P.d0.den : ℝ) * P.dn * P.dv) * (Nv * sAV P c e) := by unfold GV; ring
  rw [hGV, hsA]
  refine ⟨by positivity, ?_⟩
  rintro ⟨j, hj, hp⟩
  have hsp : 0 < AV P c e 0 + AV P c e 1 + AV P c e 2 := by interval_cases j <;> linarith
  exact mul_pos hk (mul_pos hN hsp)

set_option maxHeartbeats 1000000 in
/-- **The near region around the exact centre.**  If `nearRunX` passes, `(p*, S₀)` lies in the `(q, s)` box,
every flagged candidate has `F⁰_k(p*) − S₀ G_k(p*) = 0`, and the cube of radius `ρ₁` around `p*` contains the
chart cube `|u i| ≤ r0`, then every feasible `(R, t, S)` with `R` a point of chart 0 in that cube has
`S₀ ≤ S`. -/
theorem nearX_main {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) (hKb : 0 < Kb)
    (hwf : WF P) (hd : Dens P) (hrden : 0 < P.rden)
    {X : NearC} {cands : List Cand} {ez : List Bool} {faces : List (List XTok)}
    (hrun : nearRunX P X cands ez faces = true)
    (hcw : ∀ c ∈ cands, ∀ v ∈ c.minv, LenV P.ps v)
    {pst : Fin 3 → ℝ} {S0 : ℝ}
    (hq : ∀ k : Fin 3, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ X.D * pst k ∧ X.D * pst k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    (hs : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ X.D * S0 ∧ X.D * S0 ≤ ((nth X.qhi 3 0 : ℤ) : ℝ))
    (hez : ∀ k < cands.length, nth ez k false = true →
      pEval P.ps (F0P P (nth cands k cd0)) pst - S0 * pEval P.ps (GP P (nth cands k cd0)) pst = 0)
    (hcov : ∀ i, |pst i| + (P.r0 : ℝ) / P.rden ≤ (X.r1 : ℝ) / X.D)
    {R : M3} {u : Fin 3 → ℝ} (hc : Charts.ChartPt R P.rden 0 u) (hu : ∀ i, |u i| ≤ P.r0)
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S) :
    S0 ≤ S := by
  obtain ⟨hD, _, hqb, hcand, hlen, hruns⟩ := nearRunX_unpack hrun
  have hDr : (0 : ℝ) < X.D := by exact_mod_cast hD
  have hden : (0 : ℝ) < P.rden := by exact_mod_cast hrden
  set x : Fin 3 → ℝ := fun i => u i / P.rden with hxdef
  -- the rotation at `x`
  have hrq := chart_local hden hc (fun i => rfl : ∀ i, x i = u i / P.rden)
  obtain ⟨_, _, hmap, hNv⟩ := rotPoly_spec P.ps x
  rw [← hwf.nb] at hmap hNv
  have hlenRq : (rotPoly P.ps P.nb).1.length = 9 := by
    have := congrArg List.length hmap; simpa [QuadSem.rqList] using this
  have hNX : NX P x = 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := hNv
  have hN0 : 0 < NX P x := by rw [hNX]; positivity
  have he : ∀ a b : Fin 3, eX P x (3 * a.val + b.val) = NX P x * R a b := by
    intro a b
    have hab : 3 * a.val + b.val < (rotPoly P.ps P.nb).1.length := by rw [hlenRq]; omega
    have := map_getD hmap hab
    rw [hrq] at this
    simp only [eX]
    rw [this, hNX]
    fin_cases a <;> fin_cases b <;> rfl
  -- the face of the cube around `p*`
  set v : Fin 3 → ℝ := fun i => x i - pst i with hv
  have hvb : ∀ i, |v i| ≤ (X.r1 : ℝ) / X.D := by
    intro i
    have h1 : |x i| ≤ (P.r0 : ℝ) / P.rden := by
      simp only [hxdef]; rw [abs_div, abs_of_pos hden]; exact div_le_div_of_nonneg_right (hu i) hden.le
    have h2 : |v i| ≤ |x i| + |pst i| := by simp only [hv]; exact abs_sub _ _
    linarith [hcov i]
  obtain ⟨i, sg, hmem, hi, y, hy0, hy0', hy1, hy2, hlift⟩ := face_point v hvb
  obtain ⟨toks, htm⟩ := zip_mem (by rw [hlen]; rfl) hmem
  obtain ⟨hok, hst⟩ := hruns _ htm
  set z : Fin 3 → ℝ := fun k => (X.D : ℝ) * y k with hz
  have hroot : InL (rootX X) z := by
    have hy0'' : (X.D : ℝ) * y 0 ≤ X.r1 := by rw [le_div_iff₀ hDr] at hy0'; linarith
    have a1 := abs_le.1 hy1
    have a2 := abs_le.1 hy2
    intro k
    fin_cases k <;> simp [rootX, nth, z] <;> constructor <;> nlinarith
  obtain ⟨B, ⟨hbw, ws, hleaf⟩, hzB⟩ := xrun_cover P X ez (cfX P cands i sg) toks _ hok hst z
    ⟨rootX X, List.mem_singleton_self _, hroot⟩
  -- the seven-variable point
  set zz : Fin 7 → ℝ := ![pst 0, pst 1, pst 2, S0, y 0, y 1, y 2] with hzz
  set aa : Fin 4 → ℝ := ![X.D * pst 0, X.D * pst 1, X.D * pst 2, X.D * S0] with haa
  have hpt := pt7 hqb aa (by
    intro k; fin_cases k
    · exact hq 0
    · exact hq 1
    · exact hq 2
    · exact hs) hzB
  have hzD : (fun k => (![aa 0, aa 1, aa 2, aa 3, z 0, z 1, z 2] : Fin 7 → ℝ) k / X.D) = zz := by
    funext k; fin_cases k <;> simp [aa, z, zz] <;> field_simp
  obtain ⟨hl7, hh7, hbox7⟩ := box7_facts hqb hbw
  have hy3 : (![zz 4, zz 5, zz 6] : Fin 3 → ℝ) = y := by funext k; fin_cases k <;> rfl
  have hqx : qpv (liftZ i sg zz) = x := by
    funext k
    have : qpv (liftZ i sg zz) k = pst k + lift i sg ![zz 4, zz 5, zz 6] k := by fin_cases k <;> rfl
    rw [this, hy3, hlift]; simp [hv]
  have hq0 : qpv (zeroV zz) = pst := by
    funext k; fin_cases k <;> simp [qpv, zeroV, zz]
  have hs3 : liftZ i sg zz 3 = S0 := rfl
  have hs3' : zeroV zz 3 = S0 := rfl
  -- the leaf
  set cf := cfX P cands i sg with hcf
  have hcflen : cf.length = cands.length := by simp [hcf, cfX]
  have hcfn : ∀ k < cands.length, nth cf k ([], []) =
      (faceSubV i sg 1 (phi7 P (nth cands k cd0)), (A7 P (nth cands k cd0)).map (faceSubV i sg 0)) := by
    intro k hk; rw [hcf, cfX, LocalQMain.nth_map_of_lt _ hk _ cd0]
  unfold leafOkX at hleaf
  simp only [Bool.and_eq_true] at hleaf
  obtain ⟨⟨⟨⟨_, hidx⟩, hA⟩, hany⟩, hphi⟩ := hleaf
  have hidx' : ∀ q ∈ ws, q.1 < cands.length ∧ 0 < q.2 ∧ nth ez q.1 false = true := by
    intro q hq'
    have := List.all_eq_true.1 hidx q hq'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨hcflen ▸ this.1.1, this.1.2, this.2⟩
  have hcm : ∀ q ∈ ws, (nth cands q.1 cd0) ∈ cands := fun q hq' => LocalQMain.nth_mem (hidx' q hq').1 _
  have hmq : ∀ q ∈ ws, ∀ v ∈ (nth cands q.1 cd0).minv, LenV P.ps v := fun q hq' => hcw _ (hcm q hq')
  -- membership of the `A_j` of a candidate
  have hmemA : ∀ (c : Cand) (hm : ∀ v ∈ c.minv, LenV P.ps v) (a : Poly),
      a ∈ (A7 P c).map (faceSubV i sg 0) ↔
        ∃ j < 3, a = faceSubV i sg 0 (shiftQV P.ps P.nb (AIP P c (rotPoly P.ps P.nb).1 j)) := by
    intro c hm a
    simp only [A7, (cand_vals hwf hd hm x).2.2.1, List.map_map, List.mem_map, List.mem_range,
      Function.comp_def]
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩
  -- the value of a face polynomial of `A_j` at the point
  have hAval : ∀ (c : Cand) (hm : ∀ v ∈ c.minv, LenV P.ps v) (j : ℕ),
      WFN 7 P.ps (faceSubV i sg 0 (shiftQV P.ps P.nb (AIP P c (rotPoly P.ps P.nb).1 j))) ∧
      pEvalN 7 P.ps (faceSubV i sg 0 (shiftQV P.ps P.nb (AIP P c (rotPoly P.ps P.nb).1 j))) zz =
        AV P c (eX P x) j := by
    intro c hm j
    obtain ⟨w1, _⟩ := A7_val hwf hd hm zz j
    obtain ⟨f1, f2⟩ := faceSubV0_spec i hi sg zz w1
    refine ⟨f1, ?_⟩
    rw [f2, (A7_val hwf hd hm (liftZ i sg zz) j).2, hqx]
  have hAnn : ∀ q ∈ ws, ∀ j < 3, 0 ≤ AV P (nth cands q.1 cd0) (eX P x) j := by
    intro q hq' j hj
    have h1 := List.all_eq_true.1 hA q hq'
    rw [hcfn _ (hidx' q hq').1] at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have hm := (hmemA (nth cands q.1 cd0) (hmq q hq') _).2 ⟨j, hj, rfl⟩
    have h2 := h1.2 _ hm
    obtain ⟨w, hval⟩ := hAval (nth cands q.1 cd0) (hmq q hq') j
    have := lbNonneg_spec hb hKb hD w hl7 hh7 hbox7 h2 _ hpt
    rw [hzD, hval] at this
    exact this
  -- `Σ w_k G_k > 0`
  have hGpos : 0 < (ws.map (fun q => (q.2 : ℝ) * GV P (nth cands q.1 cd0) (eX P x) (NX P x))).sum := by
    obtain ⟨q, hq', hq2⟩ := List.any_eq_true.1 hany
    rw [hcfn _ (hidx' q hq').1] at hq2
    obtain ⟨a, ha, ha2⟩ := List.any_eq_true.1 hq2
    have hma := (hmemA (nth cands q.1 cd0) (hmq q hq') a).1 ha
    obtain ⟨j, hj, hja⟩ := hma
    rw [hja] at ha2
    obtain ⟨w, hval⟩ := hAval (nth cands q.1 cd0) (hmq q hq') j
    have hpos := lbPosX_spec hb hKb hD w hl7 hh7 hbox7 ha2 _ hpt
    rw [hzD, hval] at hpos
    have hG := fun r (hr : r ∈ ws) => GV_facts hd (c := nth cands r.1 cd0) (e := eX P x) hN0 (hAnn r hr)
    have hterm : ∀ r ∈ ws, 0 ≤ (r.2 : ℝ) * GV P (nth cands r.1 cd0) (eX P x) (NX P x) :=
      fun r hr => mul_nonneg (Nat.cast_nonneg _) (hG r hr).1
    have hw0 : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (hidx' q hq').2.1
    exact sum_map_pos ws (fun r => (r.2 : ℝ) * GV P (nth cands r.1 cd0) (eX P x) (NX P x)) hterm hq'
      (mul_pos hw0 ((hG q hq').2 ⟨j, hj, hpos⟩))
  -- `Σ w_k (F⁰_k − S₀ G_k) ≥ 0`
  have hcf1 : ∀ r ∈ cf.map (fun y => y.1), WFN 7 P.ps r := by
    intro r hr
    simp only [hcf, cfX, List.map_map, List.mem_map, Function.comp_apply] at hr
    obtain ⟨c, hc', rfl⟩ := hr
    exact (faceSubV1_spec i hi sg zz (phi7_val hwf hd (hcw c hc') zz).1).1
  have hFsum : 0 ≤ (ws.map (fun q => (q.2 : ℝ) *
      (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum := by
    obtain ⟨ww, wv⟩ := wsum7_spec ws hcf1 zz
    have h1 := lbNonneg_spec hb hKb hD ww hl7 hh7 hbox7 hphi _ hpt
    rw [hzD, wv] at h1
    have heq : ∀ q ∈ ws, F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x) =
        y 0 * pEvalN 7 P.ps (nth (cf.map (fun y => y.1)) q.1 []) zz := by
      intro q hq'
      have hk := (hidx' q hq').1
      rw [LocalQMain.nth_map_of_lt _ (hcflen ▸ hk) [] ([], []), hcfn _ hk]
      obtain ⟨pw, _⟩ := phi7_val hwf hd (hmq q hq') zz
      obtain ⟨_, f2⟩ := faceSubV1_spec i hi sg zz pw
      have v1 := (phi7_val hwf hd (hmq q hq') (liftZ i sg zz)).2
      have v0 := (phi7_val hwf hd (hmq q hq') (zeroV zz)).2
      rw [hqx, hs3] at v1
      rw [hq0, hs3', hez _ hk (hidx' q hq').2.2] at v0
      obtain ⟨⟨_, c1⟩, ⟨_, c2⟩, _, _⟩ := cand_vals hwf hd (hmq q hq') x
      rw [v1, v0, c1, c2] at f2
      have : zz 4 = y 0 := rfl
      rw [this] at f2
      linarith
    have hs : (ws.map (fun q => (q.2 : ℝ) *
        (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum =
        y 0 * (ws.map (fun q => (q.2 : ℝ) * pEvalN 7 P.ps (nth (cf.map (fun y => y.1)) q.1 []) zz)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro q hq'
      rw [heq q hq']; ring
    rw [hs]
    exact mul_nonneg hy0 h1
  -- weak duality with the weights
  exact LocalW.wdual_list' ws (fun q => (q.2 : ℝ))
    (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x))
    (fun q => GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (fun q _ => by positivity)
    (fun q hq' => cand_le_at hwf hd (hcand _ (hcm q hq')) (hmq q hq') hN0 he hLP (hAnn q hq') S0)
    hFsum hGpos

end

#assert_std_axioms PackLean.A12.NearX.nearX_main

end PackLean.A12.NearX
