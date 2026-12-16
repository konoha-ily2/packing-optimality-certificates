import PackLean.Formal.TetCase
import PackLean.Formal.TetFarKM

/-!
# RD2c stage 5: the case theorem with the mixing far trees

`TetCase.tet_case` with the far part `TetFarKM.far_certM` (the table of `D` leaves `tab`, the pairs
`PairM` whose leaves may be `M`) in place of `TetCover.far_cert`.  The proof is that of `tet_case`;
only the line giving `TetCert` differs.  Design: `plan/RD2_leaf_rules.md` §25–26.
-/

namespace PackLean.Formal.TetFarKMCase

open PackLean.D28 (Prob NTok ntreeOk Upper upperOk DTab dTabOk PairM pairOkM)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP
  PackLean.Formal.TetFar PackLean.Formal.TetReduction PackLean.Formal.TetCase
open PackLean.Formal.TetCover (corners FarConsts HLoc)
open PackLean.Formal.TetFarKM (far_certM)
open scoped Matrix Pointwise

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

noncomputable section

/-- **From the checks of `D28` (with the mixing far trees) to `IsMinEdge`.** -/
theorem tet_caseM {P : Prob} (hc : FarConsts P) (hloc : HLoc P) {tab : DTab}
    (htab : dTabOk P tab = true) {ntoks : List NTok}
    {pairs : List PairM} (hn : ntreeOk P.nden ntoks (pairs.map fun p => corners p.nb) = true)
    (hp : ∀ p ∈ pairs, pairOkM P tab p = true) {U : Upper} (hU : upperOk P U = true)
    (hc0 : 0 ≤ c0r P)
    (hneg : ∀ l < P.verts.length, ∃ l' < P.verts.length, mv (-1) (VV P l) = VV P l')
    {K KV : Set E3} {W : ℕ → E3} {m : ℕ} (hK : K = convexHull ℝ KV) (hKV : KV = W '' {l | l < m})
    (hKi : (interior K).Nonempty) {A : M3} (hA : A ∈ SO3)
    (hAV : ∀ x ∈ KV, ∃ l < P.verts.length, mv A x = VV P l)
    (hVA : ∀ l < P.verts.length, mv Aᵀ (VV P l) ∈ KV) :
    IsMinEdge K tet 2 (c0r P / (√2 / 4)) := by
  have hwf := hc.wf
  have hcert := far_certM hc hloc htab hn hp
  have hq : (0 : ℝ) < √2 / 4 := by positivity
  have hKPi : (interior (convexHull ℝ (VV P '' {l | l < P.verts.length}))).Nonempty := by
    subst hK; exact interior_rot hKi hA hAV hVA
  have hkm : (-1 : M3)ᵀ * (-1) = 1 := by simp
  have hkd : (-1 : M3).det = -1 := by simp [Matrix.det_neg]; norm_num
  refine (isMinEdge_iff _ _ _ _).2 ⟨⟨div_nonneg hc0 hq.le, ?_⟩, fun s hs hf => ?_⟩
  · have hup := TetUpper.upper_fits hwf hU
    have hAt : Aᵀ ∈ SO3 := by simpa using mul_transpose_mem_SO (Submonoid.one_mem _) hA
    have h := D16Main.fits_rot (K := convexHull ℝ (VV P '' {l | l < P.verts.length}))
      (KV := VV P '' {l | l < P.verts.length}) rfl hAt (V := W) (nv := m) ?_ ?_ hup
    · rwa [← hKV, ← hK] at h
    · rintro x ⟨l, hl, rfl⟩
      have := hVA l hl
      rw [hKV] at this
      obtain ⟨l', hl', e⟩ := this
      exact ⟨l', hl', e.symm⟩
    · intro l hl
      rw [Matrix.transpose_transpose]
      obtain ⟨l', hl', e⟩ := hAV (W l) (by rw [hKV]; exact ⟨l, hl, rfl⟩)
      exact ⟨l', hl', e.symm⟩
  · have hf' := D16Main.fits_rot hK hA hAV hVA hf
    have h := tet_lower_hull (K := convexHull ℝ (VV P '' {l | l < P.verts.length})) rfl hKPi
      (fun l hl => ⟨l, hl, rfl⟩) hkm hkd hneg hcert hs hf'
    rw [div_le_iff₀ hq]
    linarith

end

#assert_std_axioms PackLean.Formal.TetFarKMCase.tet_caseM

end PackLean.Formal.TetFarKMCase
