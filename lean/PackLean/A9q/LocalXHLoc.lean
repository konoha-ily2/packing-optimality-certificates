import PackLean.A9q.LocalXBridge
import PackLean.A9q.FarX
import PackLean.AxiomAudit

/-!
# A9q stage 4: the local hypothesis `HLocX` of the far part from the runs of the two wide K tubes

Design: `plan/A9q_dodintet_eq_design.md` §10.5.  As `DTLocalBox.hlocB_of` (way Y): a point of an n box inside the
rational tube of way Y (`inside`, `inside_spec`) and a rotation of an R box in its cube (`rInCube`, `cube_spec`)
are a point and a rotation of the wide K tube (`inside_bridge`, `cube_bridge`), where `hlocTubeX_of` gives `Low`.
The constants agree: `VXr PK = VV (toProb PX)` (`vertsEqX`), `c0v = c0X`, `kapR` is `kapE` at offset 0.

**`hlocX_of`**: the runs of `PK.tA`, `PK.tB` (`tubeRunM`), the small checks (`tubeChkX`) and the bridge
(`bridgeOkX PK PX`) ⇒ `FarX.HLocX`.
-/

namespace PackLean.A9q.LocalXHLoc

open PackLean.D28 (FE nth RBox rboxWf)
open PackLean.D45DT (Tube Prm PS fz NB nbWf inside rInCube tubeOf toProb)
open PackLean.A9q (PX)
open PackLean.A9q.LocalX
open PackLean.A9q.TowerSem (tv G8 tv_smul tv_fneg toT_ofT)
open PackLean.A9q.LocalXVal (VXr c0v kapR tXx tYx tubeG)
open PackLean.A9q.LocalXRun (HLocTubeX hlocTubeX_of tube_of)
open PackLean.A9q.LocalXBridge (inside_bridge cube_bridge tv_emb)
open PackLean.A9q.FarX (HLocX c0X kapE af as offR)
open PackLean.Formal PackLean.Formal.PolyLP
open PackLean.Formal.TetFar (VV)
open PackLean.Formal.FieldSem (fval)
open PackLean.Formal.DTLocalBox (ratR inside_spec cube_spec half_mem tubeWfB)
open PackLean.Formal.DTFar (sgn nx ny)
open PackLean.Formal.TetReduction (Low)
open scoped Matrix

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

noncomputable section

/-! ## 1. The constants -/

theorem Dc_eq : (Dc : ℝ) = 1075326960 := by
  have : Dc = 1075326960 := rfl
  rw [this]; norm_num

theorem c0v_eq : c0v = c0X := by
  unfold c0v c0X PackLean.A9q.KData.KQ.val c0n
  rw [TowerSem.tv, toT_ofT]
  rfl

theorem kn_val (i : ℕ) (hi : i < 3) : tv (kn i) / (Dc : ℝ) = PackLean.A9q.KChecks.kv i := by
  unfold PackLean.A9q.KChecks.kv PackLean.A9q.KData.KQ.val kn
  rw [TowerSem.tv, toT_ofT]
  have h := PackLean.A9q.KChecks.k_den i hi
  have e : (Dc : ℝ) = ((PackLean.A9q.KChecks.nthK PackLean.A9q.KData.k i).den : ℝ) := by
    rw [h, Dc_eq]; norm_num
  rw [e]; rfl

/-- `kapR` of the side `form` at `(x, s·y)` is `kapE form sig 0` at `(x, y)` (`s = ±1` the sign of `sig`). -/
theorem kapR_eq (form sig : ℕ) (hf : form ≤ 1) (hs : sig ≤ 1) (x y : ℝ) :
    kapR form x ((sgn sig : ℤ) * y) = kapE form sig 0 x y := by
  have hD : (Dc : ℝ) ≠ 0 := by rw [Dc_eq]; norm_num
  have k0 := kn_val 0 (by norm_num)
  have k1 := kn_val 1 (by norm_num)
  have k2 := kn_val 2 (by norm_num)
  have e : ∀ a b : ℝ, a / (Dc : ℝ) = b → a = b * Dc := fun a b h => by field_simp at h; linarith
  have k0' := e _ _ k0; have k1' := e _ _ k1; have k2' := e _ _ k2
  unfold kapR kapE offR
  interval_cases form <;> interval_cases sig <;>
    simp [kapX, nth, af, as, sgn, tv_fneg, k0', k1', k2'] <;> field_simp <;> ring

/-! ## 2. The vertices -/

theorem fval_fzero2 : fval PS (PackLean.D28.fzero 2) = 0 := by
  simp [PackLean.D28.fzero, PS, fval]

theorem verts_eq {PK : PrmX} (hb : vertsEqX PK PX = true) (hy : PX.verts.all (fun v => v.all (·.length == 2)) = true)
    (hdvK : 0 < PK.dv) (hdvY : 0 < PX.dv) (l : ℕ) : VXr PK l = VV (toProb PX) l := by
  simp only [vertsEqX, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hb
  obtain ⟨hlen, hall⟩ := hb
  have hK : (0 : ℝ) < PK.dv := by exact_mod_cast hdvK
  have hY : (0 : ℝ) < PX.dv := by exact_mod_cast hdvY
  ext j
  simp only [VXr, VV, FarAccept.vec, PackLean.D28.vecGet, PackLean.D45DT.toProb, WithLp.toLp]
  by_cases hl : l < PK.verts.length
  · have hj := hall l hl j.val (by omega)
    have hlY : l < PX.verts.length := hlen ▸ hl
    have h2 : ((nth PX.verts l []).getD j.val (PackLean.D28.fzero 2)).length = 2 := by
      have hm : nth PX.verts l [] ∈ PX.verts := by
        unfold nth; rw [List.getD_eq_getElem _ _ hlY]; exact List.getElem_mem _
      have hv := List.all_eq_true.1 hy _ hm
      rcases PackLean.Formal.DTLocalVal.getD_mem_or (nth PX.verts l []) j.val (PackLean.D28.fzero 2) with hm' | hm'
      · have := List.all_eq_true.1 hv _ hm'; simpa using this
      · rw [hm']; rfl
    have t := congrArg tv hj
    rw [tv_smul, tv_smul, tv_emb h2] at t
    push_cast at t
    show tv ((nth PK.verts l []).getD j.val tz) / PK.dv = fval PS ((nth PX.verts l []).getD j.val (PackLean.D28.fzero 2)) / PX.dv
    field_simp
    linarith
  · have e1 : nth PK.verts l [] = [] := by unfold nth; exact List.getD_eq_default _ _ (by omega)
    have e2 : nth PX.verts l [] = [] := by unfold nth; exact List.getD_eq_default _ _ (by omega)
    show tv ((nth PK.verts l []).getD j.val tz) / PK.dv = fval PS ((nth PX.verts l []).getD j.val (PackLean.D28.fzero 2)) / PX.dv
    rw [e1, e2, List.getD_nil, List.getD_nil, fval_fzero2, LocalXVal.tv_of_isZero (by decide)]
    simp

/-! ## 3. `HLocX` -/

/-- the K tube of a form -/
def tubeOfX (PK : PrmX) (form : ℕ) : TubeX := if form = 0 then PK.tA else PK.tB

theorem tubeWfB_PX (form : ℕ) (hf : form ≤ 1) : tubeWfB (tubeOf PX form) = true := by
  interval_cases form <;> decide

theorem tubeWfB_q {t : Tube} (h : tubeWfB t = true) : t.q.length = 4 ∧ t.q.all (·.length == 2) = true := by
  simp only [tubeWfB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- **`HLocX` from the runs of the two wide K tubes.** -/
theorem hlocX_of {PK : PrmX} (hb : bridgeOkX PK PX = true) (hcA : tubeChkX PK PK.tA = true)
    (hcB : tubeChkX PK PK.tB = true) {cA cB : List (List ℕ)} {DA DB : ℤ} {fA fB : List (List Char)}
    (hDA : 0 < DA) (hDB : 0 < DB)
    (hA : (tubeRunM PK PK.tA cA DA fA).1 = true) (hB : (tubeRunM PK PK.tB cB DB fB).1 = true) : HLocX := by
  have hLA := hlocTubeX_of hcA hDA hA
  have hLB := hlocTubeX_of hcB hDB hB
  simp only [bridgeOkX, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sA, sB⟩, cubA⟩, cubB⟩, insA⟩, insB⟩, hve⟩, hyv⟩, _⟩, _⟩ := hb
  have hvo : vertsOkX PK = true := by
    simp only [tubeChkX, Bool.and_eq_true] at hcA; exact hcA.1.1.2
  have hdvK : 0 < PK.dv := (LocalXRun.verts_of hvo).2
  have hdvY : 0 < PX.dv := by decide
  have hV : VXr PK = VV (toProb PX) := funext (verts_eq hve hyv hdvK hdvY)
  have hlen : PK.verts.length = PX.verts.length := by
    simp only [vertsEqX, Bool.and_eq_true, beq_iff_eq] at hve; exact hve.1
  have hnd : 0 < PX.nd := by decide
  intro form sig hform hsig nb hnw hins rb hrw hrin sx sy hsx hsy R hR u hcu hin
  have hw := tubeWfB_PX form hform
  obtain ⟨hq4, hq2⟩ := tubeWfB_q hw
  simp only [nbWf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnw
  obtain ⟨⟨⟨⟨h0, h1⟩, e0⟩, e1⟩, _⟩ := hnw
  have bx := half_mem h0 e0 hsx
  have bY := half_mem h1 e1 hsy
  -- the n box in the parallelogram of way Y
  obtain ⟨uu, ww, hu1, hu2, hww, ex, ey⟩ : ∃ uu ww : ℝ, ratR (tubeOf PX form).ulo ≤ uu ∧
      uu ≤ ratR (tubeOf PX form).uhi ∧ |ww| ≤ ratR (tubeOf PX form).r0 ∧
      nx nb sx / PX.nd = PackLean.Formal.DTLocalBox.tX (tubeOf PX form) uu ww ∧
      sgn sig * (ny nb sy / PX.nd) = PackLean.Formal.DTLocalBox.tY (tubeOf PX form) uu ww := by
    interval_cases sig
    · simp only [ite_true] at hins
      have := inside_spec hw hnd hins (X := nx nb sx) (Y := ny nb sy) bx bY
      simpa [sgn] using this
    · simp only [show (1 : ℕ) ≠ 0 from by norm_num, ite_false] at hins
      have := inside_spec hw hnd hins (X := nx nb sx) (Y := -ny nb sy)
        bx ⟨by simp only [DTFar.ny]; push_cast; linarith [bY.2], by simp only [DTFar.ny]; push_cast; linarith [bY.1]⟩
      obtain ⟨uu, ww, a1, a2, a3, a4, a5⟩ := this
      exact ⟨uu, ww, a1, a2, a3, a4, by rw [← a5]; simp [sgn]; ring⟩
  -- the R box in the cube of way Y
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, hq⟩ := cube_spec hw hrin hcu hin
  -- the K tube of the form
  obtain ⟨tK, hins', hcub', hchk, hloc, hside⟩ : ∃ tK : TubeX, insideOkX tK (tubeOf PX form) = true ∧
      cubeOkX tK (tubeOf PX form) = true ∧ tubeChkX PK tK = true ∧ HLocTubeX PK tK ∧ tK.side = form := by
    interval_cases form
    · exact ⟨PK.tA, insA, cubA, hcA, hLA, sA⟩
    · exact ⟨PK.tB, insB, cubB, hcB, hLB, sB⟩
  have hwfK : tubeWfX tK = true := by
    simp only [tubeChkX, Bool.and_eq_true] at hchk; exact hchk.1.1.1.1
  obtain ⟨htg, hK1, hK2, hK3⟩ := tube_of hwfK
  obtain ⟨u', w', hu1', hu2', hw', px, py⟩ := inside_bridge hins' htg hK1 hK2 hK3 hu1 hu2 hww
  obtain ⟨p1', p2', p3', hp1', hp2', hp3', hq'⟩ := cube_bridge hcub' htg hq4 hq2 hp1 hp2 hp3 hq
  have hL := hloc u' w' hu1' hu2' hw' p1' p2' p3' hp1' hp2' hp3' R hq'
  rw [px, py, hside, hV, hlen, c0v_eq] at hL
  rw [← ex, ← ey, kapR_eq form sig hform hsig] at hL
  exact hL

#assert_std_axioms PackLean.A9q.LocalXHLoc.hlocX_of

end

end PackLean.A9q.LocalXHLoc
