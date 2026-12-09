import PackLean.A15.TetScale
import PackLean.A15.FarCore
import PackLean.Formal.KSeg
import PackLean.A15.FarKD

/-!
# A15 stage 1: far-region soundness (equality form) -- `far_certX`

Design notes §3.1, §3.2, §7 (`plan/A15_design.md`, authors' working notes). A copy of `Formal/TetintCover.lean` (`leaf_good`, `run_cover`, `rtree_cover`,
`side_low`, `far_cert`) and `Formal/TetintFarKD.lean` (joining segments), with only three differences:

* The check is `wstepX`, `nbRunX` from `FarCore` (only the L branch uses `rInCubeIv` with interval centres).
* Side A uses `PA` (upper bound on κ, s̄ = s_hi), side B uses `PB` (lower bound on κ). The `Low` of an accepted leaf (scale cbD P, κ = kapN P) is
  moved to scale s0X/2 and the exact κ (`kapX`) by `low_cb` (s0X/2 ≤ cbD P) and `low_monoX` (direction of κ, `KapX`).
* The L-leaf hypothesis `HLocB` has scale s0X/2 and `kapX (0,1)` (stated over the interval box of the centre; it is converted to the real-centre form `HLocX`
  by `cube_pointX` in `CubeX`, at a later stage).

The n tree (`ntreeRun`, `ntree_cover_le`), acceptance (`accept_FM`, `accept_S`) and discarded leaves (`disc_trace`) are used unchanged.
-/

namespace PackLean.A15

open PackLean.D40 (Prm RBox rboxWf rboxQ rotQ split3 nth NBox nboxWf Tok WState
  rRoots NTok ntreeRun farAccept discLb decCand candOk nInN1 nInP overlapsN1 leR RatI Cen wInit)
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.TetintFar
open PackLean.Formal.TetintCover (InB Good split3_cover FarConsts InLoc cornersD ntree_cover_le
  overlaps_of nbound nthD_mem low_pS)
open PackLean.Formal.TetReduction (Low TetCert MaxRep)
open PackLean.Formal.KSeg
open PackLean.A12 PackLean.A15.ConstsData
open scoped Matrix

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

noncomputable section

/-! ## 0. Exact κ, and the direction for moving from the bounds -/

/-- Exact κ_N (scale s₀): a0 + a1·h − (25/32)·k′ + k_N. -/
def kapX (kN : RatI) (h k : ℝ) : ℝ := a0X + a1X * h + (-25 / 32) * k + (kN.1 : ℝ) / (kN.2 : ℝ)

theorem kapX_zero {kN : RatI} (h0 : kN.1 = 0) (h k : ℝ) : kapX kN h k = kapX (0, 1) h k := by
  simp [kapX, h0]

/-- Copy of `DTCover.low_mono` (to avoid importing DTCover). -/
theorem low_monoX {V : ℕ → E3} {nv : ℕ} {cb : ℝ} {p : E3} {R : M3} {κ κ' : ℝ} (hk : κ' ≤ κ)
    (h : Low V nv cb p R κ) : Low V nv cb p R κ' := by
  rcases h with ⟨μ, l0, hl0, lf, hlf, hμ, hκ⟩ | h
  · exact Or.inl ⟨μ, l0, hl0, lf, hlf, hμ, le_trans hk hκ⟩
  · exact Or.inr h

/-- What is needed, for `P` on side `side`, to move the `Low` of an accepted leaf to scale s0X/2 and the exact κ. -/
structure KapX (P : Prm) (side : ℕ) : Prop where
  cb : s0X / 2 ≤ cbD P
  kap : ∀ (kN : RatI) (h k : ℝ), 0 ≤ h → -(sgn side * kapX kN h k) ≤ -(sgn side * kapN P kN h k)

/-- Constants check for side A (Bool): s₀ ≤ s̄, a0 ≤ A0/kd, a1 ≤ A1/kd, B/kd = −25/32. -/
def kapOkA (P : Prm) : Bool :=
  leQ SUP SD (P.sbar.1, (P.sbar.2 : Int)) && leQ A0UP A0D (nth P.kap 0 0, P.kd) &&
    leQ A1UP A1D (nth P.kap 1 0, P.kd) && (nth P.kap 2 0 * 32 == -25 * P.kd)

/-- Side B: s₀ ≤ s̄, A0/kd ≤ a0, A1/kd ≤ a1, B/kd = −25/32. -/
def kapOkB (P : Prm) : Bool :=
  leQ SUP SD (P.sbar.1, (P.sbar.2 : Int)) && geQ A0UP A0D (nth P.kap 0 0, P.kd) &&
    geQ A1UP A1D (nth P.kap 1 0, P.kd) && (nth P.kap 2 0 * 32 == -25 * P.kd)

theorem kapN_eq (P : Prm) (hkd : 0 < P.kd) (kN : RatI) (h k : ℝ) :
    kapN P kN h k = ((nth P.kap 0 0 : ℤ) : ℝ) / P.kd + ((nth P.kap 1 0 : ℤ) : ℝ) / P.kd * h
      + ((nth P.kap 2 0 : ℤ) : ℝ) / P.kd * k + (kN.1 : ℝ) / (kN.2 : ℝ) := by
  have : (P.kd : ℝ) ≠ 0 := by exact_mod_cast hkd.ne'
  simp only [kapN]; field_simp

theorem cb_of {P : Prm} (h : leQ SUP SD (P.sbar.1, (P.sbar.2 : Int)) = true) : s0X / 2 ≤ cbD P := by
  have := leQ_spec h
  simp only [Int.cast_natCast] at this
  simp only [cbD, s0X]
  linarith

theorem kapX_A {P : Prm} (hkd : 0 < P.kd) (h : kapOkA P = true) : KapX P 0 := by
  simp only [kapOkA, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, h0⟩, h1⟩, hb⟩ := h
  refine ⟨cb_of hs, fun kN hh k hh0 => ?_⟩
  have e0 := a0X_eq ▸ leQ_spec h0
  have e1 := a1X_eq ▸ leQ_spec h1
  have hkd' : (0 : ℝ) < P.kd := by exact_mod_cast hkd
  have eb : ((nth P.kap 2 0 : ℤ) : ℝ) / P.kd = -25 / 32 := by
    rw [div_eq_iff hkd'.ne']
    have : ((nth P.kap 2 0 * 32 : ℤ) : ℝ) = ((-25 * P.kd : ℤ) : ℝ) := by rw [hb]
    push_cast at this; linarith
  rw [kapN_eq P hkd, eb]
  simp only [sgn, if_true, kapX]
  nlinarith [mul_le_mul_of_nonneg_right e1 hh0]

theorem kapX_B {P : Prm} (hkd : 0 < P.kd) (h : kapOkB P = true) : KapX P 1 := by
  simp only [kapOkB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, h0⟩, h1⟩, hb⟩ := h
  refine ⟨cb_of hs, fun kN hh k hh0 => ?_⟩
  have e0 := a0X_eq ▸ geQ_spec h0
  have e1 := a1X_eq ▸ geQ_spec h1
  have hkd' : (0 : ℝ) < P.kd := by exact_mod_cast hkd
  have eb : ((nth P.kap 2 0 : ℤ) : ℝ) / P.kd = -25 / 32 := by
    rw [div_eq_iff hkd'.ne']
    have : ((nth P.kap 2 0 * 32 : ℤ) : ℝ) = ((-25 * P.kd : ℤ) : ℝ) := by rw [hb]
    push_cast at this; linarith
  rw [kapN_eq P hkd, eb]
  simp only [sgn, one_ne_zero, if_false, kapX]
  nlinarith [mul_le_mul_of_nonneg_right e1 hh0]

/-! ## 1. R tree (copy of `TetintCover` §1) -/

/-- What a leaf shows (copy of `Good`; only the L branch uses `lOkX`). -/
def GoodX (P : Prm) (CI : List (List Int × List Int)) (side : ℕ) (nb : NBox) (kN : RatI)
    (b : RBox) : Prop :=
  rboxWf b = true ∧
    ((∃ c, lOkX P CI side nb b c = true) ∨
     (∃ m, m < P.rots.length ∧ discLb (rotQ (rboxQ P.den b)).1 (nth P.rots m []) > 0) ∨
     (∃ code, farAccept P side nb kN (rotQ (rboxQ P.den b)) code = true))

variable (P : Prm) (CI : List (List Int × List Int)) (side : ℕ) (nb : NBox) (kN : RatI)

theorem wstepX_ok_false (s : WState) (t : Tok) (h : s.ok = false) :
    (wstepX P CI side nb kN s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [wstepX, hst, h]

theorem foldlX_ok_false :
    ∀ (toks : List Tok) (s : WState), s.ok = false →
      (toks.foldl (wstepX P CI side nb kN) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (wstepX_ok_false P CI side nb kN s t h)

theorem leaf_goodX (b : RBox) (t : Tok) (ht : t ≠ .split)
    (hw : rboxWf b = true) (hl : leafOkX P CI side nb kN b t = true) : GoodX P CI side nb kN b := by
  refine ⟨hw, ?_⟩
  cases t with
  | split => exact absurd rfl ht
  | L c =>
    simp only [leafOkX] at hl
    exact Or.inl ⟨c, hl⟩
  | D m =>
    simp only [leafOkX, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact Or.inr (Or.inl ⟨m, hl.1, hl.2⟩)
  | A code =>
    simp only [leafOkX] at hl
    exact Or.inr (Or.inr ⟨code, hl⟩)

theorem run_coverX :
    ∀ (toks : List Tok) (s : WState), (toks.foldl (wstepX P CI side nb kN) s).ok = true →
      (toks.foldl (wstepX P CI side nb kN) s).stack = [] →
      ∀ ch y, (∃ B ∈ s.stack, InB B ch y) → ∃ B, GoodX P CI side nb kN B ∧ InB B ch y := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst ch y ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst ch y ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (wstepX P CI side nb kN s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [foldlX_ok_false P CI side nb kN toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · cases t with
        | split =>
          have hs' : (wstepX P CI side nb kN s .split).stack = (split3 B).1 :: (split3 B).2 :: rest := by
            simp [wstepX, hs]
          refine ih _ hok hst ch y ?_
          rw [hs']
          rcases split3_cover B ch y hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        | L c =>
          have : (wstepX P CI side nb kN s (.L c)).ok
              = (s.ok && rboxWf B && leafOkX P CI side nb kN B (.L c)) := by
            simp [wstepX, hs]
          rw [this, Bool.and_eq_true, Bool.and_eq_true] at hok'
          exact ⟨B, leaf_goodX P CI side nb kN B (.L c) (by simp) hok'.1.2 hok'.2, hz⟩
        | D m =>
          have : (wstepX P CI side nb kN s (.D m)).ok
              = (s.ok && rboxWf B && leafOkX P CI side nb kN B (.D m)) := by
            simp [wstepX, hs]
          rw [this, Bool.and_eq_true, Bool.and_eq_true] at hok'
          exact ⟨B, leaf_goodX P CI side nb kN B (.D m) (by simp) hok'.1.2 hok'.2, hz⟩
        | A code =>
          have : (wstepX P CI side nb kN s (.A code)).ok
              = (s.ok && rboxWf B && leafOkX P CI side nb kN B (.A code)) := by
            simp [wstepX, hs]
          rw [this, Bool.and_eq_true, Bool.and_eq_true] at hok'
          exact ⟨B, leaf_goodX P CI side nb kN B (.A code) (by simp) hok'.1.2 hok'.2, hz⟩
      · have hsub : ∀ C ∈ rest, C ∈ (wstepX P CI side nb kN s t).stack := by
          intro C hC; cases t <;> simp [wstepX, hs, hC]
        exact ih _ hok hst ch y ⟨B, hsub B hBr, hz⟩

theorem rtree_coverX (toks : List Tok) (h : (nbRunX P CI nb side kN toks).1 = true) :
    (nboxWf nb = true ∧ 0 < kN.2 ∧ side < 2 ∧ (kN.1 = 0 ∨ overlapsN1 P nb = false)) ∧
    ∀ (ch : ℕ), ch < 4 → ∀ (y : Fin 3 → ℝ), (∀ i, |y i| ≤ (P.den : ℝ)) →
      ∃ B, GoodX P CI side nb kN B ∧ InB B ch y := by
  simp only [nbRunX, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun ch hch y hy => ?_⟩
  · by_contra hc
    have hpre : (nboxWf nb && decide (kN.2 > 0) && decide (side < 2) &&
        (kN.1 == 0 || !(overlapsN1 P nb))) = false := by
      rw [Bool.eq_false_iff]
      intro he
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at he
      exact hc ⟨he.1.1.1, he.1.1.2, he.1.2, he.2⟩
    rw [foldlX_ok_false P CI side nb kN toks _ hpre] at h1
    exact Bool.false_ne_true h1
  refine run_coverX P CI side nb kN toks _ h1 h2 ch y ⟨⟨ch, -P.den, -P.den, -P.den, P.den, P.den, P.den⟩,
    ?_, ?_⟩
  · simp only [rRoots, List.mem_map, List.mem_range]; exact ⟨ch, hch, rfl⟩
  · refine ⟨rfl, fun i => ?_⟩
    have h0 := abs_le.1 (hy 0); have h1 := abs_le.1 (hy 1); have h2 := abs_le.1 (hy 2)
    fin_cases i <;> simp [QuadSem.bLo, QuadSem.bHi, OctFar.toD28, cvB] <;> constructor <;> linarith

/-! ## 2. Local-region hypothesis (stated over the interval box of the centre) -/

/-- **L-leaf hypothesis** (copy of `TetintCover.HLoc`): for rotations of the R box that fall in the interval cube of centre c, and (h, k′) in that region,
  `Low` at scale s0X/2 with the exact κ (k_N = 0). -/
def HLocB (P : Prm) (CI : List (List Int × List Int)) : Prop :=
  ∀ (c : ℕ) (ce : Cen) (iv : List Int × List Int), P.cens[c]? = some ce → CI[c]? = some iv →
    ∀ rb : RBox, rboxWf rb = true → rInCubeIv P rb iv.1 iv.2 = true →
    ∀ R ∈ SO3, MaxRep VD 4 R → ∀ u, Charts.ChartPt R P.den rb.ch u → InB rb rb.ch u →
    ∀ h k, InLoc P ce h k →
      Low VD 4 (s0X / 2) (pS ce.side h k) R (-(sgn ce.side * kapX (0, 1) h k))

/-! ## 3. One side (copy of `side_low`) -/

variable {P CI side nb kN}

theorem side_lowX (hc : FarConsts P) (hloc : HLocB P CI) (hkx : KapX P side)
    {toks : List Tok} (hrun : (nbRunX P CI nb side kN toks).1 = true)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hhk : h + k ≤ 1)
    (a1 : (nb.l0 : ℝ) ≤ h * P.nd) (a2 : h * P.nd ≤ nb.h0) (a3 : (nb.l1 : ℝ) ≤ k * P.nd)
    (a4 : k * P.nd ≤ nb.h1) {R : M3} (hR : R ∈ SO3) (hmax : MaxRep VD 4 R) :
    Low VD 4 (s0X / 2) (pS side h k) R (-(sgn side * kapX kN h k)) := by
  obtain ⟨⟨hnw, hkd, hside, hkn⟩, hcov⟩ := rtree_coverX P CI side nb kN toks hrun
  have hs : side = 0 ∨ side = 1 := by omega
  have hnd : (0 : ℝ) < P.nd := by exact_mod_cast hc.nd
  have hden : (0 : ℝ) < P.den := by exact_mod_cast hc.den
  obtain ⟨ch, hch, u, hcu⟩ := Charts.charts_cover hR hden
  obtain ⟨B, ⟨hwB, hgood⟩, hin⟩ := hcov ch hch u (fun i => abs_le.2 ⟨(hcu.1 i).1, (hcu.1 i).2⟩)
  have hBch : B.ch = ch := hin.1
  rw [← hBch] at hcu
  rcases hgood with ⟨c, hl⟩ | ⟨m, hm, hD⟩ | ⟨code, hA⟩
  · -- L leaf
    simp only [lOkX, Bool.and_eq_true] at hl
    obtain ⟨hreg, hm⟩ := hl
    have hk0 : kN.1 = 0 := by
      rcases hkn with e | e
      · exact e
      · rw [overlaps_of hc hnw hreg] at e; exact absurd e (by simp)
    rcases hce : P.cens[c]? with _ | ce
    · rw [hce] at hm; exact absurd hm (by simp)
    rcases hci : CI[c]? with _ | iv
    · rw [hce, hci] at hm; exact absurd hm (by simp)
    rw [hce, hci] at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨hsd, hreg'⟩, hcube⟩ := hm
    have hL : InLoc P ce h k := by
      refine ⟨hh, hk, hhk, ?_⟩
      by_cases ht : ce.tube = true
      · rw [ht, if_pos rfl] at hreg'
        simp only [nInN1, Bool.and_eq_true] at hreg'
        rw [if_pos ht]
        exact ⟨nbound hnd h nb.h0 _ a2 hreg'.1, nbound hnd k nb.h1 _ a4 hreg'.2⟩
      · rw [Bool.not_eq_true] at ht
        rw [ht] at hreg'
        simp only [Bool.false_eq_true, if_false, nInP, Bool.and_eq_true] at hreg'
        rw [if_neg (by simp [ht])]
        exact ⟨nbound hnd h nb.h0 _ a2 hreg'.1, nbound hnd k nb.h1 _ a4 hreg'.2⟩
    have := hloc c ce iv hce hci B hwB hcube R hR hmax u hcu (hBch ▸ hin) h k hL
    rw [hsd, ← kapX_zero hk0] at this
    exact this
  · -- discarded leaf: symmetry with large trace
    exfalso
    have htr := disc_trace hwB hD hcu (hBch ▸ hin)
    obtain ⟨hr1, hr2⟩ := hc.rots _ (nthD_mem hm [])
    have := hmax _ (rot_krot hr1 hr2)
    linarith
  · -- accepted: Low at scale cbD P with κ = kapN P, moved to s0X/2 and kapX
    refine low_monoX (hkx.kap kN h k hh) (low_cb hkx.cb ?_)
    have hok : candOk P side code = true := by
      simp only [farAccept, Bool.and_eq_true] at hA; exact hA.1
    by_cases ht : (decCand code).typ = 2
    · exact low_of_S (accept_S hc.sd hwB hA ht hcu (hBch ▸ hin))
    · have hG := accept_FM hc.msign hc.nd hc.sd hc.kd hkd hs hnw hwB hA ht hcu (hBch ▸ hin)
        (H := h * P.nd) (K := k * P.nd) a1 a2 a3 a4
      rw [mul_div_cancel_right₀ _ hnd.ne', mul_div_cancel_right₀ _ hnd.ne'] at hG
      exact low_pS hh hk hhk hs (candOk_mu hc.mus hok) hG

/-! ## 4. Far-region certificate (copy of `far_cert`) -/

/-- **Far-region certificate (equality form)**: from the n tree, the R trees of side A (`PA`) and side B (`PB`) for each listed box, and the L-leaf hypothesis,
  a `TetCert` at scale s0X/2 (pair κ_A = kapX k_N (h, k′), κ_B = −κ_A, with sum 0).
  `PA` and `PB` have the same n denominator (`hnd`). -/
theorem far_certX {PA PB : Prm} {CI : List (List Int × List Int)} (hcA : FarConsts PA)
    (hcB : FarConsts PB) (hnd : PB.nd = PA.nd) (hlA : HLocB PA CI) (hlB : HLocB PB CI)
    (hkA : KapX PA 0) (hkB : KapX PB 1) {ntoks : List NTok}
    {nboxes : List (ℤ × ℤ × ℤ × ℤ)} (hn : (ntreeRun PA.nd ntoks nboxes).1 = true)
    (hb : ∀ b ∈ nboxes, ∃ nb kN tA tB, cornersD nb = b ∧ (nbRunX PA CI nb 0 kN tA).1 = true ∧
      (nbRunX PB CI nb 1 kN tB).1 = true) :
    TetCert VD 4 (s0X / 2) := by
  intro x y hy hyx hx
  have hndr : (0 : ℝ) < PA.nd := by exact_mod_cast hcA.nd
  obtain ⟨bx, hbx, hinN⟩ := ntree_cover_le hcA.nd hn (H := (1 - x) * PA.nd) (K := (x - y) * PA.nd)
    (mul_nonneg (by linarith) hndr.le) (mul_nonneg (by linarith) hndr.le) (by nlinarith)
  obtain ⟨nb, kN, tA, tB, hcor, hA, hB⟩ := hb bx hbx
  subst hcor
  obtain ⟨a1, a2, a3, a4⟩ := hinN
  simp only [cornersD] at a1 a2 a3 a4
  have e0 : pS 0 (1 - x) (x - y) = !₂[x, y, 1] := by
    simp only [pS, if_true]
    rw [show (1 : ℝ) - (1 - x) = x by ring, show x - (x - y) = y by ring]
  have e1 : pS 1 (1 - x) (x - y) = !₂[x, -y, 1] := by
    simp only [pS, one_ne_zero, if_false]
    rw [show (1 : ℝ) - (1 - x) = x by ring, show x - (x - y) = y by ring]
  refine ⟨kapX kN (1 - x) (x - y), -kapX kN (1 - x) (x - y), by linarith,
    fun R hR hm => ?_, fun R hR hm => ?_⟩
  · have := side_lowX hcA hlA hkA hA (h := 1 - x) (k := x - y) (by linarith) (by linarith)
      (by linarith) a1 a2 a3 a4 hR hm
    rw [e0] at this
    simpa [sgn] using this
  · rw [← hnd] at a1 a2 a3 a4
    have := side_lowX hcB hlB hkB hB (h := 1 - x) (k := x - y) (by linarith) (by linarith)
      (by linarith) a1 a2 a3 a4 hR hm
    rw [e1] at this
    simpa [sgn] using this

end

/-! ## 5. Joining segments is in `A15/FarKD.lean` (no Mathlib; imported by the segment modules) -/

#assert_std_axioms PackLean.A15.far_certX PackLean.A15.side_lowX PackLean.A15.kapX_A
  PackLean.A15.kapX_B PackLean.A15.nbRunX_of

end PackLean.A15
