import PackLean.Formal.E3iFar
import PackLean.Formal.DTCase
import PackLean.A9q.KChecks

/-!
# A9q stage 3: the far certificate of dodintet at the exact scale `c₀` (way X)

Design: `plan/A9q_dodintet_eq_design.md` §2.4, `pp/global_opt/NOTES_dodintet.md` §10.3 (1, 2).

The far trees of way X (`A9q/GenX/`, theorems `segN PX (P2X nd) … = true`) are the E3i trees with the
constants `PX`: `c̄ = c_hi` (an upper bound of `c₀`) and `κ` with the gradient `k_r` (denominator `2^100`),
and the leaf constant term of `κ″` raised by `ETA · kd = 2` (`ETA = 2^−99`).  This file turns them into a
certificate at the exact `c₀` with the exact gradient `k ∈ K³` (`KData.k`):

* `low_cb`: `Low` at the scale `cb` gives `Low` at every `cb' ≤ cb` (the weights `μ` are `≥ 0`).
* `kapE form sig off`: the exact κ of a tree (the gradient `k`, the form/sign pattern of `kapForm`, the
  offset as in `treeKap`); `kapE_le`: `kapE ≤ κ_{k_r} + ETA` on `0 ≤ y ≤ x ≤ 1` (from `KChecks.k_close`).
* `ctxE c`: the context `c` with `ETA · kd = 2` added to the constant term of κ.  `Covers` does not read
  the κ of the context (`covers_ctxE`), so the segments of a GenX tree give `TreeR PX (ctxE c)`; this is
  `TreeRX c`.
* `HLocX`: what the local part (stage 4) must give — on the L leaves, `Low` at `c₀` with `kapE form sig 0`.
* `box_lowX`: one tree.  A leaves: `κ″ ≤ dual(c_hi) ≤ dual(c₀)` and `kapE ≤ κ_{k_r} + ETA ≤ κ″`;
  D leaves: impossible under `MaxRep`; L leaves: `HLocX` (offset `≤ 0`).
* `headOkX r`: the checks of a record other than the trees.  Modes 1, 2: the two forms cancel exactly
  (`offU + offL = 0`).  Mode 3: the pair sum with `k_r`, less `2 · ETA` (`4` in units of `kd = 2^100`).
* **`far_certX`**: the n tree, `headOkX` and `TreesRX` for every record, and `HLocX` ⇒
  `TetCert (VV (toProb PX)) PX.verts.length c₀`.
-/

namespace PackLean.A9q.FarX

open PackLean.D28 (RBox rboxWf nth rRoots)
open PackLean.D45DT (Prm NB TreeCtx FBoxL nbWf inside rInCube toProb tubeOf PS ntreeRunL treeKap kapForm)
open PackLean.E3h (redG redOk redBox ctxOf)
open PackLean.E3i (KD2 SQB2)
open PackLean.A9q (PX P2X)
open PackLean.A9q.Tower PackLean.A9q.KData PackLean.A9q.KChecks
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.QuadSem PackLean.Formal.TetFar
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.TetReduction (Low MaxRep TetCert)
open PackLean.Formal.CoverTreeG (InBox)
open PackLean.Formal.FarG (mat)
open PackLean.Formal.DTBase (dtExtraOk toProb_wf toProb_krot)
open PackLean.Formal.DTFar (accept_lowT kapV sgn nx ny)
open PackLean.Formal.DTCover (InR low_mono cornersN ntree_coverL nb_param lin_box)
open PackLean.Formal.TetCover (mu_max box_entries)
open PackLean.Formal.E3iFar (GoodR Covers TreeR P2g bracket2 wf_change cast_div_of chartPt_div inBox_red
  redG_pos redOk_den root_mem nx_red ny_red ny_nonneg kap_le)
open scoped Matrix

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

noncomputable section

/-! ## 1. The constants -/

/-- The exact scale `c₀ = s₀ / (2√2)`. -/
def c0X : ℝ := (nthK c0 0).val

theorem c0X_le : c0X ≤ c0r (toProb PX) := by
  have h := c0_lt_chi
  have e : c0r (toProb PX) = (PX.cnum : ℝ) / PX.cden := PackLean.Formal.DTCase.c0r_eq
  rw [e]; exact h.le

theorem PX_kd : (PX.kd : ℝ) = 2 ^ 100 := by norm_num [PX]

theorem q_eq : PX.kd / PX.koff = 2 ^ 76 := by decide +kernel

theorem dtExtraOk_PX : dtExtraOk PX = true := by decide +kernel

/-! ## 2. `Low` is monotone in the scale -/

theorem dot_bT_sum (p : E3) : dot p (bT 0) + dot p (bT 1) + dot p (bT 2) + dot p (bT 3) = 0 := by
  simp [dot, bT, Fin.sum_univ_three]; ring

/-- **`Low` at `cb` gives `Low` at every `cb' ≤ cb`.** -/
theorem low_cb {V : ℕ → E3} {nv : ℕ} {cb cb' : ℝ} (hc : cb' ≤ cb) {p : E3} {R : M3} {κ : ℝ}
    (h : Low V nv cb p R κ) : Low V nv cb' p R κ := by
  rcases h with ⟨μ, l0, hl0, lf, hlf, hμ, hκ⟩ | ⟨lf, hlf, hS⟩
  · have hμ0 : 0 ≤ μ := by
      have := dot_bT_sum p
      linarith [hμ 0, hμ 1, hμ 2, hμ 3]
    refine Or.inl ⟨μ, l0, hl0, lf, hlf, hμ, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hc hμ0]
  · exact Or.inr ⟨lf, hlf, by linarith⟩

/-! ## 3. The exact κ of a tree -/

/-- `+1` for the form `1` (B), `−1` for the form `0` (A) (`kapForm`). -/
def af (form : ℕ) : ℝ := if form = 1 then 1 else -1
/-- `+1` for `sig = 0`, `−1` for `sig = 1` (`kapForm`). -/
def as (sig : ℕ) : ℝ := if sig = 0 then 1 else -1

/-- The offset of `treeKap` over `kd`. -/
def offR (off : ℤ) : ℝ := (off : ℝ) * ((PX.kd / PX.koff : ℕ) : ℝ) / PX.kd

/-- **The exact κ of a tree**: `kapForm` with the exact gradient `k`, plus the offset. -/
def kapE (form sig : ℕ) (off : ℤ) (x y : ℝ) : ℝ :=
  af form * (kv 0 * x + kv 2) + as sig * kv 1 * y + offR off

theorem kh_eq (i : ℕ) : nth PX.kh i 0 = KR.getD i 0 := rfl

/-- `kapV PX` of `treeKap PX` is the κ with the gradient `k_r`. -/
theorem kapV_treeKap (form sig : ℕ) (off : ℤ) (hf : form ≤ 1) (hs : sig ≤ 1) (x y : ℝ) :
    kapV PX (nth (treeKap PX form sig off) 0 0) (nth (treeKap PX form sig off) 1 0)
      (nth (treeKap PX form sig off) 2 0) x y
      = af form * (krv 0 * x + krv 2) + as sig * krv 1 * y + offR off := by
  simp only [kapV, treeKap, kapForm, nth, List.getD_cons_zero, List.getD_cons_succ, offR, krv]
  rw [PX_kd]
  have e0 : PX.kh.getD 0 0 = KR.getD 0 0 := rfl
  have e1 : PX.kh.getD 1 0 = KR.getD 1 0 := rfl
  have e2 : PX.kh.getD 2 0 = KR.getD 2 0 := rfl
  rw [e0, e1, e2]
  generalize PX.kd / PX.koff = q
  interval_cases form <;> interval_cases sig <;> simp [af, as] <;> push_cast <;> ring

/-- **`kapE ≤ κ_{k_r} + ETA`** on `0 ≤ y ≤ x ≤ 1`. -/
theorem kapE_le (form sig : ℕ) (off : ℤ) (hf : form ≤ 1) (hs : sig ≤ 1) {x y : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : x ≤ 1) :
    kapE form sig off x y ≤ kapV PX (nth (treeKap PX form sig off) 0 0) (nth (treeKap PX form sig off) 1 0)
      (nth (treeKap PX form sig off) 2 0) x y + 1 / 2 ^ 99 := by
  rw [kapV_treeKap form sig off hf hs]
  have h1 := k_close (x := x) (y := y) (by rw [abs_of_nonneg hy]; exact hyx) hx
  have h2 := k_close (x := x) (y := -y) (by rw [abs_neg, abs_of_nonneg hy]; exact hyx) hx
  have a1 := (abs_le.1 h1); have a2 := (abs_le.1 h2)
  simp only [kapE, eform] at a1 a2 ⊢
  interval_cases form <;> interval_cases sig <;> simp [af, as] <;> nlinarith

/-! ## 4. The context with ETA, and the trees -/

/-- The context with `ETA · kd = 2` added to the constant term of κ. -/
def ctxE (c : TreeCtx) : TreeCtx := { c with kap := [nth c.kap 0 0, nth c.kap 1 0, nth c.kap 2 0 + 2] }

/-- `Covers` does not read the κ of the context. -/
theorem covers_ctxE {P P2 : Prm} {c c2 : TreeCtx} {k : List RBox} (h : Covers P P2 c c2 k) :
    Covers P P2 (ctxE c) c2 k := h

theorem rRootsX_eq : rRoots PX.den = rRoots PackLean.D45DT.P.den := rfl
theorem P2X_eq (nd : ℤ) : P2X nd = P2g PX nd := rfl

/-- What one tree of a GenX file shows (the leaf κ″ is above κ with `k_r` plus ETA). -/
def TreeRX (c : TreeCtx) : Prop := TreeR PX (ctxE c)

/-- The U and L trees of a record (the contexts as `E3h.ctxOf` writes them in the GenX files). -/
def TreesRX (r : FBoxL) : Prop :=
  TreeRX (ctxOf PX r.nb r.mode r.offU r.offL 0) ∧ TreeRX (ctxOf PX r.nb r.mode r.offU r.offL 1)

/-- **The local hypothesis at `c₀`** (to be given by stage 4): on every n box inside the tube of the
form and every R box in its cube, `Low` at `c₀` with the exact κ `kapE form sig 0`. -/
def HLocX : Prop :=
  ∀ (form sig : ℕ), form ≤ 1 → sig ≤ 1 → ∀ nb : NB, nbWf nb = true →
    inside PX (tubeOf PX form) [nb.l0, nb.h0]
      (if sig = 0 then [nb.l1, nb.h1] else [-nb.h1, -nb.l1]) = true →
    ∀ rb : RBox, rboxWf rb = true → rInCube PX (tubeOf PX form) rb = true →
    ∀ sx sy : ℝ, |sx| ≤ 1 → |sy| ≤ 1 → ∀ R ∈ SO3, ∀ u, Charts.ChartPt R PX.den rb.ch u →
      InBox rb rb.ch u →
        Low (VV (toProb PX)) PX.verts.length c0X
          !₂[nx nb sx / PX.nd, sgn sig * (ny nb sy / PX.nd), 1] R
          (kapE form sig 0 (nx nb sx / PX.nd) (ny nb sy / PX.nd))

theorem offR_nonpos {off : ℤ} (h : off ≤ 0) : offR off ≤ 0 := by
  unfold offR
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)

theorem kapE_off {form sig : ℕ} {off : ℤ} (h : off ≤ 0) (x y : ℝ) :
    kapE form sig off x y ≤ kapE form sig 0 x y := by
  have := offR_nonpos h
  simp only [kapE, offR, Int.cast_zero, zero_mul, zero_div] at this ⊢
  linarith

/-! ## 5. One tree -/

/-- **One tree at `c₀`.** -/
theorem box_lowX (hloc : HLocX) {form sig : ℕ} (hform : form ≤ 1) (hsig : sig ≤ 1) {nb : NB}
    (hnw : nbWf nb = true) {off : ℤ} (allowL : Bool)
    (hal : allowL = true → inside PX (tubeOf PX form) [nb.l0, nb.h0]
      (if sig = 0 then [nb.l1, nb.h1] else [-nb.h1, -nb.l1]) = true ∧ off ≤ 0)
    (ht : TreeR PX (ctxE ⟨sig, nb, treeKap PX form sig off, allowL, tubeOf PX form⟩))
    {sx sy : ℝ} (hsx : |sx| ≤ 1) (hsy : |sy| ≤ 1)
    (hxy1 : -(nx nb sx / PX.nd) ≤ sgn sig * (ny nb sy / PX.nd))
    (hxy2 : sgn sig * (ny nb sy / PX.nd) ≤ nx nb sx / PX.nd)
    (hx1 : nx nb sx / PX.nd ≤ 1) {R : M3} (hR : R ∈ SO3)
    (hmax : MaxRep (VV (toProb PX)) PX.verts.length R) :
    Low (VV (toProb PX)) PX.verts.length c0X
      !₂[nx nb sx / PX.nd, sgn sig * (ny nb sy / PX.nd), 1] R
      (kapE form sig off (nx nb sx / PX.nd) (ny nb sy / PX.nd)) := by
  have h := dtExtraOk_PX
  obtain ⟨nd2, c2, a0, a1, a2, hnd2, hk2, hka0, hka1, hka2, hsg, hnw2, ex0, ex1, ey0, ey1, hcov⟩ := ht
  have hwf := toProb_wf h
  have hden0 : 0 < PX.den := hwf.rden
  have hden : (0 : ℝ) < PX.den := by exact_mod_cast hden0
  obtain ⟨ch, hch, u, hcu⟩ := Charts.charts_cover hR hden
  obtain ⟨B, ⟨hwB, hgood⟩, hin⟩ := hcov (ch, u) (root_mem hch hcu.1)
  rcases hgood with ⟨hL, hrin⟩ | ⟨hr, hrw, hDA⟩
  · -- an L leaf
    obtain ⟨hins, hoff⟩ := hal hL
    have hl := hloc form sig hform hsig nb hnw hins B hwB hrin sx sy hsx hsy R hR u
      (hin.1 ▸ hcu) (hin.1 ▸ hin)
    exact low_mono (kapE_off hoff _ _) hl
  have hg : 0 < redG PX.den B := redG_pos hr
  have hgr : (0 : ℝ) < redG PX.den B := by exact_mod_cast hg
  have hdv : PX.den % redG PX.den B = 0 := redOk_den hr
  have hQden : 0 < PX.den / redG PX.den B :=
    Int.ediv_pos_of_pos_of_dvd hden0 hg.le (Int.dvd_of_emod_eq_zero hdv)
  have hQwf : WF (toProb { P2g PX nd2 with den := PX.den / redG PX.den B }) := wf_change hwf hnd2 hQden
  have hcQ : Charts.ChartPt R (((PX.den / redG PX.den B : ℤ)) : ℝ) ch (fun i => u i / redG PX.den B) := by
    rw [cast_div_of hg hdv]; exact chartPt_div hgr hcu
  have hinQ : InBox (redBox (redG PX.den B) B) ch (fun i => u i / redG PX.den B) := inBox_red hr hin
  obtain ⟨s, hs, hsu⟩ := box_param hrw _ hinQ.2
  obtain ⟨Nv, hNv, hN, hent⟩ := box_entries hcQ hinQ.1 hsu
  rcases hDA with ⟨m, hm, hD⟩ | ⟨v0, f0, f1, f3, h0, h1, h3, h4, hA⟩
  · -- a D leaf: impossible under `MaxRep`
    exfalso
    have htr : R.trace < (R * mat PS 2 PX.dk (nth PX.rots m [])).trace :=
      TetFar.disc_trace (P := toProb { P2g PX nd2 with den := PX.den / redG PX.den B }) hQwf bracket2
        (by positivity) hD hs hNv hent
    obtain ⟨ho, hd, hv⟩ := toProb_krot h hm
    have := hmax _ ⟨ho, hd, hv⟩
    linarith
  · -- an A leaf, checked at `c_hi` with κ″
    rw [hk2] at hA
    have hacc := accept_lowT (P := { P2g PX nd2 with den := PX.den / redG PX.den B }) c2.sig c2.nb hQwf
      bracket2 (by positivity) hA hs hsx hsy (by norm_num [P2g, KD2]) hNv hent hN
    have ex : nx c2.nb sx / ((nd2 : ℤ) : ℝ) = nx nb sx / PX.nd :=
      nx_red hwf.nden hnd2 hnw hnw2 ex0 ex1 sx
    have ey : ny c2.nb sy / ((nd2 : ℤ) : ℝ) = ny nb sy / PX.nd :=
      ny_red hwf.nden hnd2 hnw hnw2 ey0 ey1 sy
    have hacc' : kapV (P2g PX nd2) a0 a1 a2 (nx nb sx / PX.nd) (ny nb sy / PX.nd)
        ≤ dualB (toProb PX) !₂[nx nb sx / PX.nd, sgn sig * (ny nb sy / PX.nd), 1] R v0
            ![f0, f1, 0, f3] := by
      have e1 := hacc
      simp only [P2g] at e1
      rw [ex, ey, hsg] at e1
      exact e1
    have hx0 : 0 ≤ nx nb sx / PX.nd := by
      have := abs_le.2 ⟨hxy1, hxy2⟩
      linarith [abs_nonneg (sgn sig * (ny nb sy / PX.nd))]
    have hy0 : 0 ≤ ny nb sy / PX.nd := ny_nonneg hwf.nden hnw hsy
    have hyx : ny nb sy / PX.nd ≤ nx nb sx / PX.nd := by
      have h1 := abs_le.2 ⟨hxy1, hxy2⟩
      have : |sgn sig * (ny nb sy / PX.nd)| = ny nb sy / PX.nd := by
        rw [abs_mul, abs_of_nonneg hy0]; simp only [sgn]; split <;> simp
      linarith
    simp only [ctxE, nth, List.getD_cons_zero, List.getD_cons_succ] at hka0 hka1 hka2
    have hkk := kap_le (P := PX) (Q := P2g PX nd2) (by norm_num [PX]) rfl hka0 hka1 hka2 hx0 hy0
    have hE := kapE_le form sig off hform hsig (x := nx nb sx / PX.nd) hy0 hyx hx1
    have hEta : kapV PX (nth (treeKap PX form sig off) 0 0) (nth (treeKap PX form sig off) 1 0)
        (nth (treeKap PX form sig off) 2 0) (nx nb sx / PX.nd) (ny nb sy / PX.nd) + 1 / 2 ^ 99
        = kapV PX ((treeKap PX form sig off).getD 0 0) ((treeKap PX form sig off).getD 1 0)
          ((treeKap PX form sig off).getD 2 0 + 2) (nx nb sx / PX.nd) (ny nb sy / PX.nd) := by
      simp only [kapV, nth, PX_kd]; push_cast; ring
    refine low_cb c0X_le ?_
    refine Or.inl ⟨dot !₂[nx nb sx / PX.nd, sgn sig * (ny nb sy / PX.nd), 1] (bT 2), v0, h0,
      ![f0, f1, 0, f3], fun f => ?_, fun f => mu_max hxy1 hxy2 hx1 f, ?_⟩
    · fin_cases f <;> simp [h1, h3, h4]; exact lt_of_le_of_lt (Nat.zero_le _) h0
    · have hfin : kapE form sig off (nx nb sx / PX.nd) (ny nb sy / PX.nd)
          ≤ dualB (toProb PX) !₂[nx nb sx / PX.nd, sgn sig * (ny nb sy / PX.nd), 1] R v0 ![f0, f1, 0, f3] := by
        linarith
      simpa [dualB] using hfin

/-! ## 6. The pair sums and the far certificate -/

/-- The checks of a record other than the two trees (way X). -/
def headOkX (r : FBoxL) : Bool :=
  let b := r.nb
  let q : ℤ := ((PX.kd / PX.koff : ℕ) : ℤ)
  let modeOk := decide (1 ≤ r.mode ∧ r.mode ≤ 3) && (r.mode == 3 || r.offU + r.offL == 0)
  let sumOk := r.mode != 3 || [b.l0, b.h0].all (fun x =>
    decide (2 * KR.getD 0 0 * x + (2 * KR.getD 2 0 + (r.offU + r.offL) * q - 4) * PX.nd ≥ 0))
  nbWf b && modeOk && sumOk

theorem offR_add (a b : ℤ) : offR a + offR b = offR (a + b) := by
  simp only [offR]; push_cast; ring

/-- **The far certificate at `c₀`.** -/
theorem far_certX (hloc : HLocX) {ntoks : List Char} {recs : List FBoxL}
    (hn : (ntreeRunL PX.nd ntoks (recs.map fun r => cornersN r.nb)).1 = true)
    (hb : ∀ r ∈ recs, headOkX r = true ∧ TreesRX r) :
    TetCert (VV (toProb PX)) PX.verts.length c0X := by
  have hwf := toProb_wf dtExtraOk_PX
  intro x y hy hyx hx
  have hnd : (0 : ℝ) < PX.nd := by exact_mod_cast hwf.nden
  obtain ⟨bk, hbk, hin⟩ := ntree_coverL hn (X := x * PX.nd) (Y := y * PX.nd)
    (by positivity) (by nlinarith) (by nlinarith)
  obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 hbk
  obtain ⟨hro, hrU, hrL⟩ := hb r hrm
  unfold headOkX at hro
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hro
  obtain ⟨⟨hnw, hmode⟩, hsum⟩ := hro
  obtain ⟨sx, sy, hsx, hsy, hx', hy'⟩ := nb_param hnw hin
  have ex : nx r.nb sx / PX.nd = x := by rw [hx']; field_simp
  have ey : ny r.nb sy / PX.nd = y := by rw [hy']; field_simp
  set fU : ℕ := if r.mode == 2 then 0 else 1 with hfU
  set fL : ℕ := if r.mode == 1 then 0 else 1 with hfL
  refine ⟨kapE fU 0 r.offU x y, kapE fL 1 r.offL x y, ?_, fun R hR hmax => ?_, fun R hR hmax => ?_⟩
  · -- the pair sum
    obtain ⟨⟨hm1, hm3⟩, hmo⟩ := hmode
    simp only [kapE]
    have hadd : offR r.offU + offR r.offL = offR (r.offU + r.offL) := offR_add _ _
    by_cases h3 : r.mode = 3
    · have e1 : fU = 1 := by rw [hfU, h3]; rfl
      have e2 : fL = 1 := by rw [hfL, h3]; rfl
      rw [e1, e2]
      simp only [h3, bne_self_eq_false, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hsum
      obtain ⟨c1, c2⟩ := hsum
      rw [q_eq] at c1 c2
      obtain ⟨a1, a2, _, _⟩ := hin
      simp only [cornersN] at a1 a2
      have c1' : (0 : ℝ) ≤ 2 * (KR.getD 0 0 : ℝ) * r.nb.l0 + (2 * KR.getD 2 0
          + (r.offU + r.offL) * ((2 ^ 76 : ℕ) : ℝ) - 4) * PX.nd := by
        exact_mod_cast c1
      have c2' : (0 : ℝ) ≤ 2 * (KR.getD 0 0 : ℝ) * r.nb.h0 + (2 * KR.getD 2 0
          + (r.offU + r.offL) * ((2 ^ 76 : ℕ) : ℝ) - 4) * PX.nd := by
        exact_mod_cast c2
      have hl : (0 : ℝ) ≤ 2 * (KR.getD 0 0 : ℝ) * (x * PX.nd) + (2 * KR.getD 2 0
          + (r.offU + r.offL) * ((2 ^ 76 : ℕ) : ℝ) - 4) * PX.nd := by
        rcases le_total (0 : ℝ) (2 * (KR.getD 0 0 : ℝ)) with hA | hA
        · nlinarith [mul_le_mul_of_nonneg_left a1 hA]
        · nlinarith [mul_le_mul_of_nonpos_left a2 hA]
      -- `2(k_r · x + k_r,2) + off − 4/kd ≥ 0`
      have hk : 0 ≤ 2 * (krv 0 * x + krv 2) + offR (r.offU + r.offL) - 4 / 2 ^ 100 := by
        have : 0 ≤ (2 * (KR.getD 0 0 : ℝ) * (x * PX.nd) + (2 * KR.getD 2 0
            + (r.offU + r.offL) * ((2 ^ 76 : ℕ) : ℝ) - 4) * PX.nd) / (PX.nd * 2 ^ 100) := by
          apply div_nonneg _ (by positivity); linarith
        have e : (2 * (KR.getD 0 0 : ℝ) * (x * PX.nd) + (2 * KR.getD 2 0
            + (r.offU + r.offL) * ((2 ^ 76 : ℕ) : ℝ) - 4) * PX.nd) / (PX.nd * 2 ^ 100)
            = 2 * (krv 0 * x + krv 2) + offR (r.offU + r.offL) - 4 / 2 ^ 100 := by
          simp only [krv, offR, PX_kd, q_eq]; push_cast; field_simp; ring
        linarith
      have h1 := k_close (x := x) (y := y) (by rw [abs_of_nonneg hy]; exact hyx) hx
      have h2 := k_close (x := x) (y := -y) (by rw [abs_neg, abs_of_nonneg hy]; exact hyx) hx
      have b1 := (abs_le.1 h1).1; have b2 := (abs_le.1 h2).1
      simp only [eform] at b1 b2
      simp only [af, as, ite_true]
      norm_num
      nlinarith
    · have h0 : r.offU + r.offL = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hmo
        rcases hmo with h | h
        · exact absurd h h3
        · exact h
      have hz : offR (r.offU + r.offL) = 0 := by rw [h0]; simp [offR]
      have hm12 : r.mode = 1 ∨ r.mode = 2 := by omega
      rcases hm12 with h | h
      · have e1 : fU = 1 := by rw [hfU, h]; rfl
        have e2 : fL = 0 := by rw [hfL, h]; rfl
        rw [e1, e2]; simp only [af, as]; norm_num; linarith
      · have e1 : fU = 0 := by rw [hfU, h]; rfl
        have e2 : fL = 1 := by rw [hfL, h]; rfl
        rw [e1, e2]; simp only [af, as]; norm_num; linarith
  · have hl := box_lowX hloc (form := fU) (by rw [hfU]; split <;> norm_num) (by norm_num) hnw _
      (fun hal => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hal; rw [hfU]; simpa using hal) hrU hsx hsy
      (by simp only [sgn]; rw [ex, ey]; simp; linarith) (by simp only [sgn]; rw [ex, ey]; simp; linarith)
      (by rw [ex]; exact hx) hR hmax
    simp only [sgn, ex, ey] at hl
    rw [hfU] at hl ⊢; simpa using hl
  · have hl := box_lowX hloc (form := fL) (by rw [hfL]; split <;> norm_num) (by norm_num) hnw _
      (fun hal => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hal; rw [hfL]; simpa using hal) hrL hsx hsy
      (by simp only [sgn]; rw [ex, ey]; simp; linarith) (by simp only [sgn]; rw [ex, ey]; simp; linarith)
      (by rw [ex]; exact hx) hR hmax
    simp only [sgn, ex, ey] at hl
    rw [hfL] at hl ⊢; simpa using hl

/-! ## 7. The records (for the bundle) -/

/-- What `far_certX` asks of every record. -/
def RecsOkX (recs : List FBoxL) : Prop := ∀ r ∈ recs, headOkX r = true ∧ TreesRX r

theorem recsOkX_nil : RecsOkX [] := fun _ h => by simp at h

theorem recsOkX_cons {r : FBoxL} {rs : List FBoxL} (h : headOkX r = true ∧ TreesRX r)
    (t : RecsOkX rs) : RecsOkX (r :: rs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact t x hx

theorem recsOkX_append {a b : List FBoxL} (ha : RecsOkX a) (hb : RecsOkX b) : RecsOkX (a ++ b) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ha x hx
  · exact hb x hx

/-- One record from its two trees. -/
theorem rec_okX {r : FBoxL} (h : headOkX r = true)
    (hU : TreeRX (ctxOf PX r.nb r.mode r.offU r.offL 0))
    (hL : TreeRX (ctxOf PX r.nb r.mode r.offU r.offL 1)) : headOkX r = true ∧ TreesRX r :=
  ⟨h, hU, hL⟩

end

#assert_std_axioms PackLean.A9q.FarX.far_certX PackLean.A9q.FarX.box_lowX PackLean.A9q.FarX.low_cb
  PackLean.A9q.FarX.recsOkX_append PackLean.A9q.FarX.rec_okX

end PackLean.A9q.FarX
