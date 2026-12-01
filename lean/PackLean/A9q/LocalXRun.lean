import PackLean.A9q.LocalXTree
import PackLean.A9q.LocalXChk
import PackLean.Formal.DTLocalRun

/-!
# A9q stage 4: `tubeRunM` gives the local lemma of a K tube (`hlocTubeX_of`)

Design: `plan/A9q_dodintet_eq_design.md` §10.5.  The tower form of `Formal/DTLocalRun.lean` (A9k 7c-3, way Y).

`tubeRunM P t cands D faces` true and the small checks `tubeChkX P t` ⇒ `HLocTubeX P t`: at every point
`(u, w, p₁, p₂, p₃)` of the K tube and every rotation `R` of `q_c ⊗ (1, p)`, the left branch of `Low` at the scale
`c₀` with the exact κ of the side (vertices `VXr P`).
-/

namespace PackLean.A9q.LocalXRun

open PackLean.D28 (FE Mono Poly nth fadd fsmul)
open PackLean.D45DT (BV BTOP Rat2 toD lroots LB LS)
open PackLean.A9q.LocalX
open PackLean.A9q.TowerSem (tv G8 TS tv_add g8_add tv_smul g8_smul tv_tI g8_tI tsg_nonneg brk_of_sqbOk)
open PackLean.A9q.PolySemT (pEvalN WFN)
open PackLean.A9q.LocalXVal
open PackLean.A9q.LocalXTree
open PackLean.Formal PackLean.Formal.PolyLP
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.TetReduction (Low)
open PackLean.Formal.DTLocalBox (ratR ratR_neg aff2 QRotT)
open PackLean.Formal.DTLocalTree (X5 Y6 InLB face_point)
open PackLean.Formal.DTLocalRun (toD_val)
open PackLean.Formal.DTLocalVal (getD_mem_or)
open scoped Matrix

noncomputable section

/-! ## 1. The small checks -/

theorem g8_nth {l : List FE} (h : l.all (·.length == 8) = true) (i : ℕ) : G8 (nth l i tz) := by
  unfold nth
  rcases getD_mem_or l i tz with hm | hm
  · have := List.all_eq_true.1 h _ hm
    simpa [G8] using this
  · rw [hm]; rfl

theorem tube_of {t : TubeX} (h : tubeWfX t = true) :
    tubeG t ∧ 0 < t.ulo.2 ∧ 0 < t.uhi.2 ∧ 0 < t.r0.2 := by
  simp only [tubeWfX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨h4, g8_nth h5, g8_nth h6, g8_nth h7⟩, h1, h2, h3⟩

theorem verts_of {P : PrmX} (h : vertsOkX P = true) : vertsG P ∧ 0 < P.dv := by
  simp only [vertsOkX, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun v j => ?_, h.1⟩
  rcases getD_mem_or P.verts v [] with hv | hv
  · have hl := List.all_eq_true.1 h.2 _ hv
    rcases getD_mem_or (P.verts.getD v []) j tz with hj | hj
    · unfold nth; have := List.all_eq_true.1 hl _ hj; simpa [G8] using this
    · unfold nth; rw [hj]; rfl
  · unfold nth; rw [hv, List.getD_nil]; rfl

theorem consts_of (h : constsLenX = true) (side : ℕ) : constG side := by
  simp only [constsLenX, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1, fun i => ?_⟩
  unfold kapX
  split_ifs
  · exact g8_nth h.2 i
  · exact g8_nth h.1.2 i

/-! ## 2. The weights -/

/-- `n·dl·(b₂ − b_f)` at `(u, w)` (real). -/
def GrX (t : TubeX) (bf : List ℤ) (u w : ℝ) : ℝ :=
  ((nth (nth BV BTOP []) 0 0 - nth bf 0 0 : ℤ) : ℝ) *
      (tv (nth t.p0 0 tz) + u * tv (nth t.d 0 tz) + w * ((nth t.w 0 0 : ℤ) : ℝ))
    + ((nth (nth BV BTOP []) 1 0 - nth bf 1 0 : ℤ) : ℝ) *
      (tv (nth t.p0 1 tz) + u * tv (nth t.d 1 tz) + w * ((nth t.w 1 0 : ℤ) : ℝ))
    + ((nth (nth BV BTOP []) 2 0 - nth bf 2 0 : ℤ) : ℝ) * t.dl

theorem nWX_val {t : TubeX} (ht : tubeG t) (U W : Rat2) (i : ℕ) (hi : i < 2) :
    G8 (nWX t U W i) ∧ tv (nWX t U W i) = (U.2 : ℝ) * W.2 * tv (nth t.p0 i tz) + (U.1 : ℝ) * W.2 * tv (nth t.d i tz)
      + (W.1 : ℝ) * (nth t.w i 0 : ℤ) * U.2 := by
  have hne : i ≠ 2 := by omega
  unfold nWX
  rw [if_neg hne]
  have g1 := g8_smul ((U.2 : ℤ) * W.2) (ht.2.1 i)
  have g2 := g8_smul (U.1 * (W.2 : ℤ)) (ht.2.2.1 i)
  refine ⟨g8_add (g8_add g1 g2) (g8_tI _), ?_⟩
  rw [tv_add (g8_add g1 g2) (g8_tI _), tv_add g1 g2, tv_smul, tv_smul, tv_tI]
  push_cast; ring

theorem sWX_val {t : TubeX} (ht : tubeG t) (bf : List ℤ) (U W : Rat2) (hU : 0 < U.2) (hW : 0 < W.2) :
    tv (sWX t U W bf) = U.2 * W.2 * GrX t bf (ratR U) (ratR W) := by
  have hU' : (U.2 : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hW' : (W.2 : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  obtain ⟨a0, e0⟩ := nWX_val ht U W 0 (by norm_num)
  obtain ⟨a1, e1⟩ := nWX_val ht U W 1 (by norm_num)
  have a2 : G8 (nWX t U W 2) := by show G8 (tI _); exact g8_tI _
  have e2 : tv (nWX t U W 2) = (t.dl : ℝ) * U.2 * W.2 := by
    show tv (tI ((t.dl : Int) * U.2 * W.2)) = _
    rw [tv_tI]; push_cast; ring
  unfold sWX
  rw [tv_add (g8_add (g8_smul _ a0) (g8_smul _ a1)) (g8_smul _ a2), tv_add (g8_smul _ a0) (g8_smul _ a1),
    tv_smul, tv_smul, tv_smul, e0, e1, e2]
  simp only [GrX, ratR]
  field_simp

theorem GrX_nonneg {t : TubeX} (hw : weightsOkX t = true) (ht : tubeWfX t = true) {bf : List ℤ} (hbf : bf ∈ BV)
    {u w : ℝ} (hu1 : ratR t.ulo ≤ u) (hu2 : u ≤ ratR t.uhi) (hw' : |w| ≤ ratR t.r0) : 0 ≤ GrX t bf u w := by
  obtain ⟨htg, hlo, hhi, hr0⟩ := tube_of ht
  refine aff2 (GrX t bf) (fun X Y => by simp only [GrX]; ring) ⟨hu1, hu2⟩ (abs_le.1 hw') ?_
  intro a b ha hb
  obtain ⟨U, hU, hUp, rfl⟩ : ∃ U ∈ [t.ulo, t.uhi], 0 < U.2 ∧ a = ratR U := by
    rcases ha with rfl | rfl
    · exact ⟨t.ulo, by simp, hlo, rfl⟩
    · exact ⟨t.uhi, by simp, hhi, rfl⟩
  obtain ⟨W, hW, hWp, rfl⟩ : ∃ W ∈ [((-t.r0.1, t.r0.2) : Rat2), t.r0], 0 < W.2 ∧ b = ratR W := by
    rcases hb with rfl | rfl
    · exact ⟨(-t.r0.1, t.r0.2), by simp, hr0, by rw [ratR_neg]⟩
    · exact ⟨t.r0, by simp, hr0, rfl⟩
  have h1 : tsg (sWX t U W bf) ≥ 0 := by
    simp only [weightsOkX, List.all_eq_true, decide_eq_true_eq] at hw
    exact hw U hU W hW bf hbf
  have h2 := sWX_val htg bf U W hUp hWp
  have hk : (0 : ℝ) < U.2 * W.2 := by positivity
  have h3 : (0 : ℝ) ≤ U.2 * W.2 * GrX t bf (ratR U) (ratR W) := by rw [← h2]; exact tsg_nonneg h1
  exact (mul_nonneg_iff_of_pos_left hk).1 h3

/-- **The weights**: on the parallelogram of the tube, `n·b_f ≤ n·b₂`. -/
theorem weights_specX {t : TubeX} (hw : weightsOkX t = true) (ht : tubeWfX t = true) {u w : ℝ}
    (hu1 : ratR t.ulo ≤ u) (hu2 : u ≤ ratR t.uhi) (hw' : |w| ≤ ratR t.r0) (f : Fin 4) :
    dot !₂[tXx t u w, tYx t u w, 1] (bT f) ≤ dot !₂[tXx t u w, tYx t u w, 1] (bT 2) := by
  have hdl := (tube_of ht).1.1
  have hd : (t.dl : ℝ) ≠ 0 := by exact_mod_cast hdl.ne'
  have hdl' : (0 : ℝ) < t.dl := by exact_mod_cast hdl
  have hmem : nth BV f.val [] ∈ BV := by fin_cases f <;> decide
  have hG := GrX_nonneg hw ht hmem hu1 hu2 hw'
  have e : (t.dl : ℝ) * (dot !₂[tXx t u w, tYx t u w, 1] (bT 2) - dot !₂[tXx t u w, tYx t u w, 1] (bT f))
      = GrX t (nth BV f.val []) u w := by
    fin_cases f <;> simp [dot, Fin.sum_univ_three, bT, BV, BTOP, nth, GrX, tXx, tYx] <;> field_simp <;> ring
  rw [← e] at hG
  have := (mul_nonneg_iff_of_pos_left hdl').1 hG
  linarith

/-! ## 3. The local lemma of a K tube -/

/-- **The local lemma of one K tube.** -/
def HLocTubeX (P : PrmX) (t : TubeX) : Prop :=
  ∀ u w : ℝ, ratR t.ulo ≤ u → u ≤ ratR t.uhi → |w| ≤ ratR t.r0 →
  ∀ p1 p2 p3 : ℝ, |p1| ≤ ratR t.r0 → |p2| ≤ ratR t.r0 → |p3| ≤ ratR t.r0 →
  ∀ R : M3, QRotT R (qcX t p1 p2 p3) →
    Low (VXr P) P.verts.length c0v !₂[tXx t u w, tYx t u w, 1] R (kapR t.side (tXx t u w) (tYx t u w))

theorem lroots_length (D ulo uhi r0 : ℤ) : (lroots D ulo uhi r0).length = 8 := rfl

theorem hlocTubeX_of {P : PrmX} {t : TubeX} (hc : tubeChkX P t = true)
    {cands : List (List ℕ)} {D : ℤ} {faces : List (List Char)} (hD : 0 < D)
    (hrun : (tubeRunM P t cands D faces).1 = true) : HLocTubeX P t := by
  simp only [tubeChkX, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hwf, hwt⟩, hvo⟩, hcl⟩, hsq⟩ := hc
  obtain ⟨htg, hlo2, hhi2, hr02⟩ := tube_of hwf
  obtain ⟨hV, hdv⟩ := verts_of hvo
  have hk := consts_of hcl t.side
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : TS.Brk P.sqb ((2 : ℝ) ^ P.sqk) := brk_of_sqbOk hsq
  have hK : (0 : ℝ) < (2 : ℝ) ^ P.sqk := by positivity
  -- the run
  unfold tubeRunM at hrun
  rcases hcs : tubeCands P t cands with _ | cs
  · simp [hcs] at hrun
  rw [hcs] at hrun
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrun
  obtain ⟨hlen, hres⟩ := hrun
  have hcs' := hcs
  unfold tubeCands at hcs'
  dsimp only at hcs'
  split_ifs at hcs' with hsp
  simp only [Option.some.injEq] at hcs'
  simp only [Bool.and_eq_true, List.all_eq_true] at hsp
  obtain ⟨hsp, hcd⟩ := hsp
  intro u w hu1' hu2' hw' p1 p2 p3 hp1 hp2 hp3 R hQ
  -- the root face
  have hfr : ∀ fi < 8, (faceRunM P t cs D fi (nth faces fi [])).1 = true := by
    intro fi hfi
    exact hres _ (List.mem_map.2 ⟨fi, List.mem_range.2 (by omega), rfl⟩)
  rcases hu1 : toD D t.ulo with _ | ulo
  · have := hfr 0 (by norm_num); simp [faceRunM, hu1] at this
  rcases hu2 : toD D t.uhi with _ | uhi
  · have := hfr 0 (by norm_num); simp [faceRunM, hu1, hu2] at this
  rcases hr : toD D t.r0 with _ | r0
  · have := hfr 0 (by norm_num); simp [faceRunM, hu1, hu2, hr] at this
  have eLo := toD_val hlo2 hu1
  have eHi := toD_val hhi2 hu2
  have eR := toD_val hr02 hr
  have bU1 : (ulo : ℝ) ≤ D * u := by rw [eLo]; exact mul_le_mul_of_nonneg_left hu1' hDr.le
  have bU2 : D * u ≤ (uhi : ℝ) := by rw [eHi]; exact mul_le_mul_of_nonneg_left hu2' hDr.le
  have bR : ∀ s : ℝ, |s| ≤ ratR t.r0 → D * |s| ≤ (r0 : ℝ) := fun s hs => by
    rw [eR]; exact mul_le_mul_of_nonneg_left hs hDr.le
  obtain ⟨B, hB, r, y, hr0', hX, hBz⟩ := face_point hD bU1 bU2 (bR w hw') (bR p1 hp1) (bR p2 hp2) (bR p3 hp3)
  obtain ⟨fi, hfi, hBi⟩ := List.getElem_of_mem hB
  rw [lroots_length] at hfi
  have hface := hfr fi hfi
  unfold faceRunM at hface
  rw [hu1, hu2, hr] at hface
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hface
  obtain ⟨⟨⟨_, hok⟩, hst⟩, _⟩ := hface
  have hroot : nth (lroots D ulo uhi r0) fi ⟨[], []⟩ = B := by
    unfold nth; rw [List.getD_eq_getElem _ _ (by rw [lroots_length]; exact hfi), hBi]
  rw [hroot] at hok hst
  obtain ⟨B', hgood, hz⟩ := ltreeM_cover _ _ _ hok hst _ ⟨B, by simp, hBz⟩
  obtain ⟨ci, e00, e01, mid, rad, hci, hc, hwB, hloB, hhiB, v, hv, hvp⟩ := hgood
  -- the candidate of the leaf
  simp only [candsM, List.length_map] at hci hc
  have hcsl : cs.length = cands.length := by rw [← hcs']; simp
  have hci' : ci < cands.length := hcsl ▸ hci
  set cd := cands[ci]'hci' with hcd_def
  have hcdm : cd ∈ cands := List.getElem_mem hci'
  have hsome := hsp _ (List.mem_map.2 ⟨cd, hcdm, rfl⟩)
  obtain ⟨sv, hs⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨a0, a1, lam⟩ := sv
  have hcsi : cs[ci]'hci = (a0, a1, lam) := by
    simp only [← hcs', List.getElem_map, ← hcd_def, hs, Option.getD_some]
  have hc' : (e00, e01, mid, rad) = (a0, a1, (midRad P.sqb lam).1, (midRad P.sqb lam).2) := by
    rw [← hc]
    unfold nth
    rw [List.getD_eq_getElem _ _ (by simpa using hci), List.getElem_map, hcsi]
  simp only [Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc'
  have hcd4 := hcd cd hcdm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcd4
  have hlt : ∀ j < 4, nth cd j 0 < P.verts.length := by
    intro j hj
    unfold nth
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hcd4.2 _ (List.getElem_mem _)
  have hWF := cand_WF hV htg hk hlt
  obtain ⟨h00, h01, hlam, hsplit⟩ := splitE0X_spec hWF hs
  -- the leaf: e0 + r·Λ ≥ 0
  have hz1 : (0 : ℝ) ≤ (fun k => (D : ℝ) * Y6 u r y k) 1 := by
    show (0 : ℝ) ≤ (D : ℝ) * r
    exact mul_nonneg hDr.le hr0'
  have hpos := leaf_posM (c := ⟨D, _, _⟩) hK hb hD hwB hloB hhiB hv hvp h00 h01 hlam hz hz1
  have hY : (fun k => (D : ℝ) * Y6 u r y k / D) = Y6 u r y := by
    funext k; field_simp
  simp only [hY] at hpos
  have hY0 : (D : ℝ) * Y6 u r y 0 / D = u := by simp [Y6]; field_simp
  have hY1 : (D : ℝ) * Y6 u r y 1 / D = r := by simp [Y6]; field_simp
  simp only [hY0, hY1] at hpos
  rw [← hsplit, hX] at hpos
  -- the value of the candidate polynomial
  obtain ⟨_, hval⟩ := cand_valX (x := ![u, w, p1, p2, p3]) hdv hV htg hk hlt (R := R) (by exact hQ)
  rw [hval] at hpos
  have hS : (0 : ℝ) < 4 * Dc * t.dl * P.dv *
      ((qcX t p1 p2 p3).1 ^ 2 + (qcX t p1 p2 p3).2.1 ^ 2 + (qcX t p1 p2 p3).2.2.1 ^ 2
        + (qcX t p1 p2 p3).2.2.2 ^ 2) := by
    have := hQ.1
    have h1 : (0 : ℝ) < Dc := by exact_mod_cast Dc_pos
    have h3 : (0 : ℝ) < t.dl := by exact_mod_cast htg.1
    have h4 : (0 : ℝ) < P.dv := by exact_mod_cast hdv
    positivity
  have hdual := (mul_nonneg_iff_of_pos_left hS).1 hpos
  -- the left branch of `Low`
  have hl0 : nth cd 0 0 < P.verts.length := hlt 0 (by norm_num)
  have hlf : ∀ f, lfOf cd f < P.verts.length := by
    intro f; fin_cases f
    · exact hlt 1 (by norm_num)
    · exact hlt 2 (by norm_num)
    · exact hlt 1 (by norm_num)
    · exact hlt 3 (by norm_num)
  refine Or.inl ⟨dot !₂[tXx t u w, tYx t u w, 1] (bT 2), nth cd 0 0, hl0, lfOf cd, hlf,
    fun f => weights_specX hwt hwf hu1' hu2' hw' f, ?_⟩
  have := sub_nonneg.1 hdual
  exact this

#assert_std_axioms PackLean.A9q.LocalXRun.hlocTubeX_of PackLean.A9q.LocalXRun.weights_specX

end

end PackLean.A9q.LocalXRun
