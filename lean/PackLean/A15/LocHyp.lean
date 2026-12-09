import PackLean.A15.LocCen
import PackLean.A15.LocSur
import PackLean.A15.CubeX
import PackLean.Formal.TetintLocal
import PackLean.Formal.TetintLocalKD

/-!
# A15 stage 1: local-region soundness -- part 4: the local-region hypothesis `hlocX_of` (copy of `TetintLocal.hloc_of`)

Design notes §4.2, §16.5 (`plan/A15_design.md`, authors' working notes). From the tree per face (`LSeg`, whose items are the substitute items `itemX`),
`surOk` per candidate (N3, `LocSur.sur_spec`), the value of the candidate polynomial (N4, `LocSound.locPXT_val`),
the value of the centre rotation (`LocCen.centerMQX_PV`) and the cube at an interval centre (N5, `CubeX.cube_pointX`),
derive the local-region hypothesis `HLocB P CI` used by the far-region certificate.
-/

namespace PackLean.A15

open PackLean.D40 (Prm Cen Cand Poly Mono LBox LTok LState lstep rootBox faceList fullW zlo zdeg
  splitP decCand candOkLoc candOk nth ratToD padd e0Ok shiftLb RBox rboxWf)
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.TetintPoly PackLean.Formal.TetintFar
  PackLean.Formal.TetintCover
open PackLean.Formal.TetintLocalTree (InL LGood lrun_cover y6 splitP_tube splitP_point e0Ok_tube
  e0Ok_point mono_tube mono_point len5')
open PackLean.Formal.TetintLocal (rootBox_tube rootBox_point face_tube face_point ratToD_val
  lam_WF wf_of)
open PackLean.Formal.TetintLocalKD (LSeg)
open PackLean.Formal.TetintLocalCube (xpt)
open PackLean.Formal.TetintLocalForm (qmulR)
open PackLean.Formal.TetReduction (Low MaxRep)
open PackLean.A12 PackLean.A15.ConstsData

noncomputable section

/-! ## 1. Tools for monomial values -/

theorem mval_congr : ∀ (m : Mono) (x X : ℕ → ℝ), (∀ i < m.length, x i = X i) →
    mval m x = mval m X
  | [], _, _, _ => rfl
  | a :: m, x, X, h => by
    simp only [mval]
    rw [h 0 (by simp), mval_congr m _ _ (fun i hi => h (i + 1) (by simp; omega))]

theorem pv_congr5 {p : Poly} (hp : WF 5 p) {x X : ℕ → ℝ} (h : ∀ i < 5, x i = X i) :
    pv p x = pv p X := by
  unfold pv
  congr 1
  apply List.map_congr_left
  intro e he
  rw [mval_congr e.1 x X (fun i hi => h i (by rw [hp e he] at hi; exact hi))]

theorem abs_mval_le : ∀ (m : Mono) (y : ℕ → ℝ), (∀ i < m.length, |y i| ≤ 1) → |mval m y| ≤ 1
  | [], _, _ => by simp [mval]
  | a :: m, y, h => by
    simp only [mval, abs_mul, abs_pow]
    have h0 : |y 0| ≤ 1 := h 0 (by simp)
    have ih := abs_mval_le m (fun i => y (i + 1)) (fun i hi => h (i + 1) (by simp; omega))
    have hp : |y 0| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) h0
    calc |y 0| ^ a * |mval m fun i => y (i + 1)| ≤ 1 * 1 :=
          mul_le_mul hp ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem zlo_ge (tube : Bool) (j : ℕ) : (-1 : ℝ) ≤ ((nth (zlo tube) j 0 : ℤ) : ℝ) := by
  have : -1 ≤ nth (zlo tube) j 0 := by
    cases tube <;> simp only [zlo, nth, Bool.false_eq_true, if_false, if_true] <;>
      rcases j with _ | _ | _ | _ | _ | j <;> simp
  exact_mod_cast this

theorem tube_bounds {h r z0 z1 z2 z3 : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : ∀ j < 4, -1 ≤ [z0, z1, z2, z3].getD j 0 ∧ [z0, z1, z2, z3].getD j 0 ≤ 1) :
    (∀ m : Mono, m.length = 5 → zdeg true m = 0 →
      0 ≤ mval m (xpt h (r * z0) (r * z1) (r * z2) (r * z3))) ∧
    (∀ m : Mono, m.length = 5 → zdeg true m ≠ 0 →
      |mval m (xpt h (r * z0) (r * z1) (r * z2) (r * z3))| ≤ r) := by
  constructor
  · intro m hm hz0
    obtain ⟨a, b, c, d, f, rfl⟩ := len5' hm
    simp only [zdeg, if_true, nth, List.getD_cons_zero, List.getD_cons_succ] at hz0
    have : b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    have e : mval [a, 0, 0, 0, 0] (xpt h (r * z0) (r * z1) (r * z2) (r * z3)) = h ^ a := by
      simp [mval, xpt]
    rw [e]; exact pow_nonneg hh a
  · intro m hm hz1
    obtain ⟨a, b, c, d, f, rfl⟩ := len5' hm
    simp only [zdeg, if_true, nth, List.getD_cons_zero, List.getD_cons_succ] at hz1
    rw [mono_tube a b c d f hz1, abs_mul, abs_of_nonneg hr]
    have hm1 := abs_mval_le [a, b + c + d + f - 1, b, c, d, f] (y6 h r z0 z1 z2 z3) (by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact abs_le.2 ⟨by simp only [y6, List.getD_cons_zero]; linarith,
          by simp only [y6, List.getD_cons_zero]; exact hh1⟩
      · exact abs_le.2 ⟨by simp only [y6, List.getD_cons_zero, List.getD_cons_succ]; linarith,
          by simp only [y6, List.getD_cons_zero, List.getD_cons_succ]; exact hr1⟩
      · exact abs_le.2 (hz 0 (by norm_num))
      · exact abs_le.2 (hz 1 (by norm_num))
      · exact abs_le.2 (hz 2 (by norm_num))
      · exact abs_le.2 (hz 3 (by norm_num)))
    nlinarith [abs_nonneg (mval [a, b + c + d + f - 1, b, c, d, f] (y6 h r z0 z1 z2 z3))]

theorem point_bounds {r z0 z1 z2 z3 z4 : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : ∀ j < 5, -1 ≤ [z0, z1, z2, z3, z4].getD j 0 ∧ [z0, z1, z2, z3, z4].getD j 0 ≤ 1) :
    (∀ m : Mono, m.length = 5 → zdeg false m = 0 →
      0 ≤ mval m (xpt (r * z0) (r * z1) (r * z2) (r * z3) (r * z4))) ∧
    (∀ m : Mono, m.length = 5 → zdeg false m ≠ 0 →
      |mval m (xpt (r * z0) (r * z1) (r * z2) (r * z3) (r * z4))| ≤ r) := by
  constructor
  · intro m hm hz0
    obtain ⟨a, b, c, d, f, rfl⟩ := len5' hm
    have hd : PackLean.D40.mdeg [a, b, c, d, f] = a + b + c + d + f := by simp [mdeg_eq]; ring
    simp only [zdeg, Bool.false_eq_true, if_false, hd] at hz0
    have : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 := by omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    simp [mval]
  · intro m hm hz1
    obtain ⟨a, b, c, d, f, rfl⟩ := len5' hm
    have hd : PackLean.D40.mdeg [a, b, c, d, f] = a + b + c + d + f := by simp [mdeg_eq]; ring
    simp only [zdeg, Bool.false_eq_true, if_false, hd] at hz1
    rw [mono_point a b c d f hz1, abs_mul, abs_of_nonneg hr]
    have hm1 := abs_mval_le [a + b + c + d + f - 1, a, b, c, d, f] (y6 r z0 z1 z2 z3 z4) (by
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact abs_le.2 ⟨by simp only [y6, List.getD_cons_zero]; linarith,
          by simp only [y6, List.getD_cons_zero]; exact hr1⟩
      · exact abs_le.2 (hz 0 (by norm_num))
      · exact abs_le.2 (hz 1 (by norm_num))
      · exact abs_le.2 (hz 2 (by norm_num))
      · exact abs_le.2 (hz 3 (by norm_num))
      · exact abs_le.2 (hz 4 (by norm_num)))
    nlinarith [abs_nonneg (mval [a + b + c + d + f - 1, a, b, c, d, f] (y6 r z0 z1 z2 z3 z4))]

/-! ## 2. Form of the substitute polynomial -/

theorem surOk_len {tube : Bool} {e : ℕ} {ents : List SEnt} {p : Poly}
    (h : surOk tube e ents p = true) : ∀ x ∈ ents, x.1.length = 5 := by
  simp only [surOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  intro x hx
  exact h.1.1.2 x.1 (List.mem_map_of_mem hx)

theorem pmOf_WF {ents : List SEnt} (h : ∀ x ∈ ents, x.1.length = 5) : WF 5 (pmOf ents) := by
  unfold pmOf
  apply psum_WF
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  intro e he
  split_ifs at he with h0
  · simp at he
  · simp only [List.mem_singleton] at he
    rw [he]
    exact h x hx

/-! ## 3. One leaf: from the check of the substitute items to exact candidate polynomial ≥ 0 -/

theorem leaf_tube {du : ℤ} (hdu : 0 < du) {ents : List SEnt} {e : ℕ} {p : Poly}
    (hs : surOk true e ents p = true) {B : LBox} (hl1 : B.lo.length = 6) (hl2 : B.hi.length = 6)
    (hw : (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) B.lo B.hi).all id = true)
    (he0 : e0Ok du true (itemOf true ents).1 B.lo B.hi = true)
    (hsh : 0 < shiftLb du (itemOf true ents).2 B.lo B.hi)
    {h r z0 z1 z2 z3 : ℝ} (hB : InL du B (y6 h r z0 z1 z2 z3))
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : ∀ j < 4, -1 ≤ [z0, z1, z2, z3].getD j 0 ∧ [z0, z1, z2, z3].getD j 0 ≤ 1)
    {x : ℕ → ℝ} (hg : x 5 = gX) (hx : ∀ i < 5, x i = xpt h (r * z0) (r * z1) (r * z2) (r * z3) i) :
    0 ≤ pv p x := by
  set X := xpt h (r * z0) (r * z1) (r * z2) (r * z3) with hX
  have hWF : WF 5 (pmOf ents) := pmOf_WF (surOk_len hs)
  obtain ⟨hb0, hb1⟩ := tube_bounds hh hh1 hr hr1 hz
  have hmx : ∀ m : Mono, m.length = 5 → mval m x = mval m X := fun m hm =>
    mval_congr m x X (fun i hi => hx i (by omega))
  have hsur := sur_spec hs hg hr (fun m hm hz0 => by rw [hmx m hm]; exact hb0 m hm hz0)
    (fun m hm hz1 => by rw [hmx m hm]; exact hb1 m hm hz1)
  rw [itemOf_eq] at he0 hsh
  have hsplit := splitP_tube hWF h r z0 z1 z2 z3
  have hE : 0 ≤ pv (splitP true (pmOf ents)).1 X :=
    e0Ok_tube hdu hWF he0 (by simpa [y6] using (hB 0 (by norm_num)).1)
      (by simpa [y6] using (hB 0 (by norm_num)).2) _ _ _ _
  have hLW : WF 6 (padd (splitP true (pmOf ents)).2 (pconst6 (-(eOf true ents)))) :=
    padd_WF (lam_WF _ _) (pconst6_WF _)
  have hLam := shiftLb_pos hdu (by rw [hl1]; exact hLW) (by rw [hl1, hl2]) (wf_of hl1 hl2 hw) _
    (fun i hi => hB i (by rw [hl1] at hi; exact hi)) hsh
  rw [pv_padd, pv_pconst6] at hLam
  push_cast at hLam
  have hPm : pv (pmOf ents) x = pv (pmOf ents) X := pv_congr5 hWF (fun i hi => hx i hi)
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have : 0 ≤ 2 ^ e * pv p x := by nlinarith [mul_nonneg hr hLam.le]
  exact (mul_nonneg_iff_of_pos_left h2e).1 this

theorem leaf_point {du : ℤ} (hdu : 0 < du) {ents : List SEnt} {e : ℕ} {p : Poly}
    (hs : surOk false e ents p = true) {B : LBox} (hl1 : B.lo.length = 6) (hl2 : B.hi.length = 6)
    (hw : (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) B.lo B.hi).all id = true)
    (he0 : e0Ok du false (itemOf false ents).1 B.lo B.hi = true)
    (hsh : 0 < shiftLb du (itemOf false ents).2 B.lo B.hi)
    {r z0 z1 z2 z3 z4 : ℝ} (hB : InL du B (y6 r z0 z1 z2 z3 z4))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : ∀ j < 5, -1 ≤ [z0, z1, z2, z3, z4].getD j 0 ∧ [z0, z1, z2, z3, z4].getD j 0 ≤ 1)
    {x : ℕ → ℝ} (hg : x 5 = gX)
    (hx : ∀ i < 5, x i = xpt (r * z0) (r * z1) (r * z2) (r * z3) (r * z4) i) :
    0 ≤ pv p x := by
  set X := xpt (r * z0) (r * z1) (r * z2) (r * z3) (r * z4) with hX
  have hWF : WF 5 (pmOf ents) := pmOf_WF (surOk_len hs)
  obtain ⟨hb0, hb1⟩ := point_bounds hr hr1 hz
  have hmx : ∀ m : Mono, m.length = 5 → mval m x = mval m X := fun m hm =>
    mval_congr m x X (fun i hi => hx i (by omega))
  have hsur := sur_spec hs hg hr (fun m hm hz0 => by rw [hmx m hm]; exact hb0 m hm hz0)
    (fun m hm hz1 => by rw [hmx m hm]; exact hb1 m hm hz1)
  rw [itemOf_eq] at he0 hsh
  have hsplit := splitP_point hWF r z0 z1 z2 z3 z4
  have hE : 0 ≤ pv (splitP false (pmOf ents)).1 X := e0Ok_point he0 X
  have hLW : WF 6 (padd (splitP false (pmOf ents)).2 (pconst6 (-(eOf false ents)))) :=
    padd_WF (lam_WF _ _) (pconst6_WF _)
  have hLam := shiftLb_pos hdu (by rw [hl1]; exact hLW) (by rw [hl1, hl2]) (wf_of hl1 hl2 hw) _
    (fun i hi => hB i (by rw [hl1] at hi; exact hi)) hsh
  rw [pv_padd, pv_pconst6] at hLam
  push_cast at hLam
  have hPm : pv (pmOf ents) x = pv (pmOf ents) X := pv_congr5 hWF (fun i hi => hx i hi)
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have : 0 ≤ 2 ^ e * pv p x := by nlinarith [mul_nonneg hr hLam.le]
  exact (mul_nonneg_iff_of_pos_left h2e).1 this

/-! ## 4. Local-region hypothesis -/

/-- Data of the local-region check (proved once per case). -/
structure LocDataX (P : Prm) (CI : List (List ℤ × List ℤ)) : Prop where
  du : 0 < P.du
  qd : 0 < P.qd
  r0 : 0 < P.r0.2
  hm : 0 < P.hmax.2
  r0le : P.r0.1 ≤ P.r0.2
  hmle : P.hmax.1 ≤ P.hmax.2
  hmD : ∃ v, ratToD P.du P.hmax = some v
  rD : ∃ v, ratToD P.du P.r0 = some v
  mus : ∀ m ∈ P.mus, 0 < m
  cens : ∀ (c : ℕ) (ce : Cen), P.cens[c]? = some ce → c < 7 ∧ (ce.side = 0 ∨ ce.side = 1)
  ci : ∀ (c : ℕ) (iv : List ℤ × List ℤ), CI[c]? = some iv →
    (∀ j < 4, ((nth iv.1 j 0 : ℤ) : ℝ) / P.qd ≤ cenX c j ∧ cenX c j ≤ ((nth iv.2 j 0 : ℤ) : ℝ) / P.qd) ∧
    ∃ j < 4, 0 < nth iv.1 j 0 ∨ nth iv.2 j 0 < 0
  runs : ∀ (c : ℕ) (ce : Cen), P.cens[c]? = some ce → ∃ IT : List (Bool × Poly × Poly),
    (∀ it ∈ IT, ∃ code e ents, it = itemX P ce.side ce.tube code ents ∧ (decCand code).typ ≠ 2 ∧
      surOk ce.tube e ents (locPXT ce.side (mkTab ce.side (centerMQX c)) (decCand code)) = true) ∧
    ∀ (fidx fi : ℕ) (fv : ℤ), (faceList ce.tube)[fidx]? = some (fi, fv) → ∃ lo hi toks,
      rootBox P ce.tube fi fv = some (lo, hi) ∧
      LSeg P ce.tube (fullW P ce.tube) IT [⟨lo, hi⟩] toks []

/-- The point (h, k′, p₁, p₂, p₃, gX). -/
def x6 (h k p1 p2 p3 : ℝ) : ℕ → ℝ := fun i => [h, k, p1, p2, p3, gX].getD i 0

theorem decCand_top (code : ℕ) : (decCand code).top < 4 := by
  simp only [decCand]; omega

theorem decCand_vs (code : ℕ) : ∀ f < 4, nth (decCand code).vs f 0 < 4 := by
  intro f hf
  interval_cases f <;> simp only [decCand, nth, List.getD_cons_zero, List.getD_cons_succ] <;> omega

theorem SD_pos : (0 : ℝ) < SD := by unfold SD; norm_num
theorem KDX_pos : (0 : ℝ) < KDX := by unfold KDX; norm_num

/-- **Local-region hypothesis** (copy of `TetintLocal.hloc_of`). -/
theorem hlocX_of {P : Prm} {CI : List (List ℤ × List ℤ)} (hd : LocDataX P CI) : HLocB P CI := by
  intro c ce iv hce hci rb hwf hcube R hR hmax u hcu hin h k hL
  obtain ⟨hc7, hside⟩ := hd.cens c ce hce
  obtain ⟨hivb, j0, hj0, hnz⟩ := hd.ci c iv hci
  have hqd : (0 : ℝ) < P.qd := by exact_mod_cast hd.qd
  -- the exact centre lies in the intervals and is nonzero
  have ha : ∀ j < 4, ((nth iv.1 j 0 : ℤ) : ℝ) / P.qd
      ≤ CubeX.af (cenX c 0) (cenX c 1) (cenX c 2) (cenX c 3) j ∧
      CubeX.af (cenX c 0) (cenX c 1) (cenX c 2) (cenX c 3) j ≤ ((nth iv.2 j 0 : ℤ) : ℝ) / P.qd := by
    intro j hj
    interval_cases j <;> exact hivb _ (by norm_num)
  have hne : cenX c j0 ≠ 0 := by
    obtain ⟨hl, hu⟩ := hivb j0 hj0
    intro h0
    rw [h0] at hl hu
    rcases hnz with hp | hn
    · have : (0 : ℝ) < ((nth iv.1 j0 0 : ℤ) : ℝ) / P.qd := div_pos (by exact_mod_cast hp) hqd
      linarith
    · have : ((nth iv.2 j0 0 : ℤ) : ℝ) / P.qd < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hqd
      linarith
  have hA : 0 < cenX c 0 ^ 2 + cenX c 1 ^ 2 + cenX c 2 ^ 2 + cenX c 3 ^ 2 := by
    have := mul_self_pos.2 hne
    interval_cases j0 <;> nlinarith [sq_nonneg (cenX c 0), sq_nonneg (cenX c 1),
      sq_nonneg (cenX c 2), sq_nonneg (cenX c 3)]
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, Qv, hQv, hpt⟩ :=
    CubeX.cube_pointX hd.r0 hd.qd ha hA hcube hcu hin
  obtain ⟨hrq, hN⟩ := hpt
  -- the point x and the value of the centre rotation
  set x := x6 h k p1 p2 p3 with hx
  have hg : x 5 = gX := rfl
  obtain ⟨hD0, -, -⟩ := cen_facts hc7
  set Dr : ℝ := (cenDen c : ℝ) with hDr
  have hDr0 : 0 < Dr := by rw [hDr]; exact_mod_cast hD0
  obtain ⟨hM0, hQ0⟩ := centerMQX_PV (x := x) hg hc7
  set q := qmulR (cenX c 0) (cenX c 1) (cenX c 2) (cenX c 3) 1 p1 p2 p3 with hq
  have hqc : qcX c x = (Dr * q.1, Dr * q.2.1, Dr * q.2.2.1, Dr * q.2.2.2) := by
    simp only [qcX, hq, qmulR, hx, x6, List.getD_cons_zero, List.getD_cons_succ, ← hDr]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
  have hM : ∀ t < 9, PV6 x (nth (centerMQX c).1 t [])
      ((Dr ^ 2 * Qv) * OctFar.rN R (t / 3) (t % 3)) := by
    intro t ht
    refine (hM0 t ht).congr ?_
    rw [hqc]
    simp only
    rw [rqList_smul Dr _ _ _ _ t ht, hrq t ht]
    ring
  have hQ : PV6 x (centerMQX c).2 (Dr ^ 2 * Qv) := by
    refine hQ0.congr ?_
    rw [hqc, ← hN]
    simp only
    ring
  have hQv' : 0 < Dr ^ 2 * Qv := by positivity
  obtain ⟨hh0, hk0, hhk, hreg⟩ := hL
  -- Low from candidate polynomial ≥ 0
  have fin : ∀ code, (decCand code).typ ≠ 2 → candOkLoc P ce.side code = true →
      0 ≤ pv (locPXT ce.side (mkTab ce.side (centerMQX c)) (decCand code)) x →
      Low VD 4 (s0X / 2) (pS ce.side h k) R (-(sgn ce.side * kapX (0, 1) h k)) := by
    intro code ht hok hP
    have hv := locPXT_val hg hside ht (decCand_top code) (decCand_vs code) hM hQ
    rw [hv.2] at hP
    have hc : 0 < 8 * (SD : ℝ) * KDX * (Dr ^ 2 * Qv) := by
      have := SD_pos; have := KDX_pos; positivity
    have h2 := (mul_nonneg_iff_of_pos_left hc).1 hP
    have hx0 : x 0 = h := rfl
    have hx1 : x 1 = k := rfl
    rw [hx0, hx1] at h2
    have hok' : candOk P ce.side code = true := by
      simp only [candOkLoc, Bool.and_eq_true] at hok; exact hok.1
    exact low_pS hh0 hk0 hhk hside (candOk_mu hd.mus hok') (by linarith)
  -- tree per face
  obtain ⟨IT, hIT, hfaces⟩ := hd.runs c ce hce
  have leaf : ∀ (fidx fi : ℕ) (fv : ℤ), (faceList ce.tube)[fidx]? = some (fi, fv) → ∃ lo hi,
      rootBox P ce.tube fi fv = some (lo, hi) ∧
      ∀ y, InL P.du ⟨lo, hi⟩ y → ∃ B, LGood P ce.tube IT B ∧ InL P.du B y := by
    intro fidx fi fv hf
    obtain ⟨lo, hi, toks, hrb, hseg⟩ := hfaces fidx fi fv hf
    refine ⟨lo, hi, hrb, fun y hy => ?_⟩
    obtain ⟨ho, hs⟩ := hseg
    exact lrun_cover P ce.tube _ IT toks _ ho hs y ⟨_, List.mem_singleton_self _, hy⟩
  -- constants
  obtain ⟨hmD, hhm⟩ := hd.hmD
  obtain ⟨rD, hrD⟩ := hd.rD
  have hm2 : (0 : ℝ) < (P.hmax.2 : ℝ) := by exact_mod_cast hd.hm
  have hr2 : (0 : ℝ) < (P.r0.2 : ℝ) := by exact_mod_cast hd.r0
  have hr12 : (P.r0.1 : ℝ) ≤ (P.r0.2 : ℝ) := by exact_mod_cast hd.r0le
  have hm12 : (P.hmax.1 : ℝ) ≤ (P.hmax.2 : ℝ) := by exact_mod_cast hd.hmle
  have ehm := ratToD_val hhm
  have hdu' : (0 : ℝ) < P.du := by exact_mod_cast hd.du
  have erD := ratToD_val hrD
  have toD : ∀ t : ℝ, t * (P.r0.2 : ℝ) ≤ P.r0.1 → (P.du : ℝ) * t ≤ rD := by
    intro t ht
    have : (P.du : ℝ) * t * P.r0.2 ≤ rD * P.r0.2 := by rw [erD]; nlinarith
    exact le_of_mul_le_mul_right this hr2
  have toDh : ∀ t : ℝ, t * (P.hmax.2 : ℝ) ≤ P.hmax.1 → (P.du : ℝ) * t ≤ hmD := by
    intro t ht
    have : (P.du : ℝ) * t * P.hmax.2 ≤ hmD * P.hmax.2 := by rw [ehm]; nlinarith
    exact le_of_mul_le_mul_right this hm2
  have le1r : ∀ t : ℝ, t * (P.r0.2 : ℝ) ≤ P.r0.1 → t ≤ 1 := by
    intro t ht
    by_contra hc; push_neg at hc; nlinarith
  by_cases htube : ce.tube = true
  · -- tube
    rw [htube, if_pos rfl] at hreg
    obtain ⟨hhm', hkr⟩ := hreg
    have hh1 : h ≤ 1 := by by_contra hc; push_neg at hc; nlinarith
    obtain ⟨r, z0, z1, z2, z3, fidx, fi, fv, hf, hr0, hrle, ek, e1, e2, e3, hz⟩ :=
      face_tube k p1 p2 p3 hk0
    obtain ⟨lo, hi, hrb, hcov⟩ := leaf fidx fi fv (by rw [htube]; exact hf)
    rw [htube] at hrb hcov
    have hrr0 : r * (P.r0.2 : ℝ) ≤ P.r0.1 := by
      have : r * (P.r0.2 : ℝ) ≤ max (max k |p1|) (max |p2| |p3|) * P.r0.2 :=
        mul_le_mul_of_nonneg_right hrle hr2.le
      refine le_trans this ?_
      rcases max_choice (max k |p1|) (max |p2| |p3|) with hc | hc <;> rw [hc]
      · rcases max_choice k |p1| with hc' | hc' <;> rw [hc'] <;> assumption
      · rcases max_choice |p2| |p3| with hc' | hc' <;> rw [hc'] <;> assumption
    have hrr := toD r hrr0
    set y := y6 h r z0 z1 z2 z3 with hy
    have hyin : InL P.du ⟨lo, hi⟩ y := by
      refine rootBox_tube hd.du hhm hrD hrb y
        (by simp only [hy, y6, List.getD_cons_zero]; exact mul_nonneg hdu'.le hh0)
        (by simpa [hy, y6] using toDh h hhm')
        (by simp only [hy, y6, List.getD_cons_zero, List.getD_cons_succ]; exact mul_nonneg hdu'.le hr0)
        (by simpa [hy, y6] using hrr) fun j hj => ?_
      simpa [hy, y6, Nat.add_comm 2 j] using hz j hj
    obtain ⟨B, ⟨hl1, hl2, hw, it, hit, hit1, he0, hsh⟩, hB⟩ := hcov y hyin
    obtain ⟨code, e, ents, rfl, ht, hsur⟩ := hIT it hit
    simp only [itemX] at hit1 he0 hsh
    rw [htube] at he0 hsh hsur
    refine fin code ht hit1 (leaf_tube hd.du hsur hl1 hl2 hw he0 hsh hB hh0 hh1 hr0 (le1r r hrr0)
      (fun j hj => ⟨le_trans (zlo_ge true j) (hz j hj).2.1, (hz j hj).2.2⟩) hg ?_)
    intro i hi
    interval_cases i
    · rfl
    · exact ek
    · exact e1
    · exact e2
    · exact e3
  · -- point
    have htf : ce.tube = false := by simpa using htube
    rw [if_neg htube] at hreg
    obtain ⟨hhr, hkr⟩ := hreg
    obtain ⟨r, z0, z1, z2, z3, z4, fidx, fi, fv, hf, hr0, hrle, eh, ek, e1, e2, e3, hz⟩ :=
      face_point h k p1 p2 p3 hh0 hk0
    obtain ⟨lo, hi, hrb, hcov⟩ := leaf fidx fi fv (by rw [htf]; exact hf)
    rw [htf] at hrb hcov
    have hrr0 : r * (P.r0.2 : ℝ) ≤ P.r0.1 := by
      have : r * (P.r0.2 : ℝ) ≤ max (max h k) (max |p1| (max |p2| |p3|)) * P.r0.2 :=
        mul_le_mul_of_nonneg_right hrle hr2.le
      refine le_trans this ?_
      rcases max_choice (max h k) (max |p1| (max |p2| |p3|)) with hc | hc <;> rw [hc]
      · rcases max_choice h k with hc' | hc' <;> rw [hc'] <;> assumption
      · rcases max_choice |p1| (max |p2| |p3|) with hc' | hc' <;> rw [hc']
        · assumption
        · rcases max_choice |p2| |p3| with hc'' | hc'' <;> rw [hc''] <;> assumption
    have hrr := toD r hrr0
    set y := y6 r z0 z1 z2 z3 z4 with hy
    have hyin : InL P.du ⟨lo, hi⟩ y := by
      refine rootBox_point hd.du hhm hrD hrb y
        (by simp only [hy, y6, List.getD_cons_zero]; exact mul_nonneg hdu'.le hr0)
        (by simpa [hy, y6] using hrr) fun j hj => ?_
      simpa [hy, y6, Nat.add_comm 1 j] using hz j hj
    obtain ⟨B, ⟨hl1, hl2, hw, it, hit, hit1, he0, hsh⟩, hB⟩ := hcov y hyin
    obtain ⟨code, e, ents, rfl, ht, hsur⟩ := hIT it hit
    simp only [itemX] at hit1 he0 hsh
    rw [htf] at he0 hsh hsur
    refine fin code ht hit1 (leaf_point hd.du hsur hl1 hl2 hw he0 hsh hB hr0 (le1r r hrr0)
      (fun j hj => ⟨le_trans (zlo_ge false j) (hz j hj).2.1, (hz j hj).2.2⟩) hg ?_)
    intro i hi
    interval_cases i
    · exact eh
    · exact ek
    · exact e1
    · exact e2
    · exact e3


/-- The side B constants `PB` differ from `PA` only in κ: the local-region hypothesis carries over unchanged. -/
theorem hlocB_congr {P Q : Prm} {CI : List (List ℤ × List ℤ)} (hc : Q.cens = P.cens)
    (hd : Q.den = P.den) (hr : Q.r0 = P.r0) (hh : Q.hmax = P.hmax) (hP : HLocB P CI) :
    HLocB Q CI := by
  intro c ce iv hce hci rb hwf hcube R hR hmax u hcu hin h k hL
  have e1 : rInCubeIv Q rb iv.1 iv.2 = rInCubeIv P rb iv.1 iv.2 := by
    unfold rInCubeIv; rw [hd, hr]
  have e2 : InLoc Q ce h k = InLoc P ce h k := by unfold InLoc; rw [hh, hr]
  rw [hc] at hce
  rw [e1] at hcube
  rw [e2] at hL
  rw [hd] at hcu
  exact hP c ce iv hce hci rb hwf hcube R hR hmax u hcu hin h k hL

end

end PackLean.A15
