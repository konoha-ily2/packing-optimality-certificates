import PackLean.A12.Main
import PackLean.A12.Test.CubDodNearMain
import PackLean.P1k.CubDodEq
import PackLean.Formal.CaseBridge
import PackLean.Formal.PolytopeSolids

/-!
# A13 (F10, 2026-12-06): **cubindod, `s* = s₀`** — the exact lower bound, and the equality from one feasible point

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the degree-32 `f`
(`f6_cubindod_minpoly`, `Pf`) in `[gl, gh] / 2^4000`.  The container `dod` is `{y | NC j · y ≤ σ}` with
`σ = (2 + √5)/2` (`C₀ = 1 + √5/2`), so the near region (`CubDodNearMain.near_eq`, `S₀ = (2 + √5)/2 · γ`)
is `σ γ ≤ S`.

* **`cubindod_eq`**: there is such a `γ` with
  * (lower) two cubes fit in `s • dod` only if `γ ≤ s`: the far region `P1k.CubDodEq.far_eq`, the near
    region `near_eq` and `σ γ ≤ S̄` (`gap`), through `A12.Main.le_of_fits_far_near`;
  * (equality) if the LP of `Pe` has a feasible point at `S = σ γ`, then `IsMinEdge cube dod 2 γ`
    (`A12.Main.isMinEdge_of_far_near`).  The feasible point (the exact upper bound, F9) is the next stage.
-/

namespace PackLean.A12.Test.CubDodMain

open PackLean.A12 PackLean.A12.Main PackLean.A12.Test PackLean.A12.Test.CubDodKD
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot cubeCert dodCert cube_ok dod_ok cube_Vs dod_eq_H fval_five)
open PackLean.Formal.CaseBridge (pieceOk contOk piece_of cont_of)
open PackLean.Formal.Cases.CubDod (esK pA dA piV psF esC esP kC dk piN)
open PackLean.P1k.CubDodEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem piece_ok : pieceOk Pe cubeCert esK pA dA piV = true := by decide +kernel
theorem cont_ok : contOk Pe dodCert psF esC esP kC dk piN = true := by decide +kernel
theorem wf_ok : wfOk Pe = true := by decide +kernel
theorem nsym_ok : nsymOk Pe = true := by decide +kernel

/-- `σ = (2 + √5)/2`. -/
theorem hσ : fval psF kC / dk * dodCert.D = (2 + √5) / 2 := by
  have h1 : psF = [5] := rfl
  have h2 : kC = [-5, 3] := rfl
  have h3 : dk = 5 := rfl
  have h4 : dodCert.ps = [5] := rfl
  have h5 : dodCert.off = [25, 11] := rfl
  have h6 : dodCert.doff = 8 := rfl
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Polytope.Cert.D, h1, h2, h3, h4, h5, h6, fval_five, fval_five]
  push_cast
  linear_combination (33 / 40 : ℝ) * hs

theorem sqrt5_le : √5 ≤ 559016994374947424102293417183 / 250000000000000000000000000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem gh_le : ((gh : ℝ) / DG) ≤ 183108770635879889832783843751 / 200000000000000000000000000000 := by
  have hD : (0 : ℝ) < (DG : ℝ) := by
    have : (0 : ℤ) < DG := by decide +kernel
    exact_mod_cast this
  rw [div_le_div_iff₀ hD (by norm_num)]
  have : gh * 200000000000000000000000000000 ≤ 183108770635879889832783843751 * DG := by
    decide +kernel
  exact_mod_cast this

theorem gl_pos : 0 < ((gl : ℝ) / DG) := by
  have hD : (0 : ℤ) < DG := by decide +kernel
  have hg : (0 : ℤ) < gl := by decide +kernel
  have : (0 : ℝ) < (DG : ℝ) := by exact_mod_cast hD
  have : (0 : ℝ) < (gl : ℝ) := by exact_mod_cast hg
  positivity

theorem sb_eq : Sb Pe = 2344292128946263419001193 / 1208925819614629174706176 := by
  rw [Sb, show Pe.sbar = (2344292128946263419001193, 1208925819614629174706176) from rfl]
  push_cast
  rfl

/-- **`σ γ ≤ S̄`** for every `γ ≤ gh / 2^4000`. -/
theorem gap {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ (gh : ℝ) / DG) : (2 + √5) / 2 * γ ≤ Sb Pe := by
  rw [sb_eq]
  have h1 := sqrt5_le
  have h2 := hγ.trans gh_le
  have h3 : (2 + √5) / 2 * γ ≤ (2 + 559016994374947424102293417183 / 250000000000000000000000000000) / 2 *
      (183108770635879889832783843751 / 200000000000000000000000000000) := by
    apply mul_le_mul (by linarith) h2 h0 (by norm_num)
  refine h3.trans ?_
  norm_num

/-- **cubindod, `s* = s₀`**: the lower bound, and the equality from one feasible point of the LP at `σ γ`. -/
theorem cubindod_eq : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    (∀ s : ℝ, 0 ≤ s → Fits cube dod 2 s → γ ≤ s) ∧
    ((∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
        R t ((2 + √5) / 2 * γ)) → IsMinEdge cube dod 2 γ) := by
  obtain ⟨γ, hγ, hf, hnear⟩ := CubDodNearMain.near_eq
  have hwf := wf_of_ok wf_ok
  obtain ⟨hA, hAV, hVA⟩ := piece_of hwf cube_ok piece_ok
  obtain ⟨hCin, hCout⟩ := cont_of hwf dod_ok dod_eq_H cont_ok
  rw [hσ] at hCin hCout
  have hγ0 : 0 < γ := gl_pos.trans_le hγ.1
  have hσ0 : (0 : ℝ) < (2 + √5) / 2 := by positivity
  have hK : cube = convexHull ℝ cubeCert.Vs := by rw [cube_Vs]; rfl
  have hg := gap hγ0.le hγ.2
  refine ⟨γ, hγ, hf, fun s hs hfit => ?_, fun hup => ?_⟩
  · exact le_of_fits_far_near P1k.CubDodEq.consts_ok P1k.CubDodEq.bridge_ok P1k.CubDodEq.far_eq hσ0
      (fun hc hu _ _ h => hnear hc hu h) hg hK hA hAV hVA hCin hs hfit
  · exact isMinEdge_of_far_near P1k.CubDodEq.consts_ok P1k.CubDodEq.bridge_ok P1k.CubDodEq.far_eq hσ0
      hγ0 (fun hc hu _ _ h => hnear hc hu h) hg hup hK hA hAV hVA hCin hCout (nsym_of hwf nsym_ok)

end

#assert_std_axioms PackLean.A12.Test.CubDodMain.cubindod_eq

end PackLean.A12.Test.CubDodMain
