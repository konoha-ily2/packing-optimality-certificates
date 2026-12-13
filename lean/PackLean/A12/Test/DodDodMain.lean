import PackLean.A12.Main
import PackLean.A12.Test.DodDodNearSMain
import PackLean.P1k.DodDodEq
import PackLean.Formal.CaseBridge
import PackLean.Formal.PolytopeSolids
import PackLean.Formal.Cases.DodDod

/-!
# A14 stage 2 (2026-12-07): **dodindod, `s* = s₀`** — the exact lower bound, and the equality from one feasible point

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic degree-28 `Pf`
(`f6_dodindod_poly` rescaled by `γ = lK · s₀`, `lK = 56110`) in `[gl, gh] / 2^4000`, `s₀ = γ / lK`.  The container
`dod` is `{y | NC j · y ≤ σ}` with `σ = 1 + √5/2`, so the near region (`DodDodNearSMain.near_eq_s`,
`S₀ = (1 + √5/2) · (γ / lK)`) is `σ s₀ ≤ S`.

* **`dodindod_eq`**: there is such a `γ` with
  * (lower) two dodecahedra fit in `s • dod` only if `γ / lK ≤ s`: the far region `P1k.DodDodEq.far_eq`, the near
    region `near_eq_s` and `σ s₀ ≤ S̄` (`gap`), through `A12.Main.le_of_fits_far_near`;
  * (equality) if the LP of `Pe` has a feasible point at `S = σ s₀`, then `IsMinEdge dod dod 2 (γ / lK)`
    (`A12.Main.isMinEdge_of_far_near`).  The feasible point (the exact upper bound) is `DodDodUp`.
-/

namespace PackLean.A12.Test.DodDodMain

open PackLean.A12 PackLean.A12.Main PackLean.A12.Test PackLean.A12.Test.DodDodKD
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot dodCert dod_ok dod_Vs dod_eq_H fval_five)
open PackLean.Formal.CaseBridge (pieceOk contOk piece_of cont_of)
open PackLean.Formal.Cases.DodDod (esK pA dA piV psF esC esP kC dk piN)
open PackLean.P1k.DodDodEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem piece_ok : pieceOk Pe dodCert esK pA dA piV = true := by decide +kernel
theorem cont_ok : contOk Pe dodCert psF esC esP kC dk piN = true := by decide +kernel
theorem wf_ok : wfOk Pe = true := by decide +kernel
theorem nsym_ok : nsymOk Pe = true := by decide +kernel

/-- `σ = 1 + √5/2`. -/
theorem hσ : fval psF kC / dk * dodCert.D = 1 + √5 / 2 := by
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

theorem sqrt5_le : √5 ≤ 22360679774997896964091736687312762354408 / 10000000000000000000000000000000000000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem gh_le : ((gh : ℝ) / DG) ≤ 1115241285776852562700992710711393644058907950 / 10000000000000000000000000000000000000000 := by
  have hD : (0 : ℝ) < (DG : ℝ) := by
    have : (0 : ℤ) < DG := by decide +kernel
    exact_mod_cast this
  rw [div_le_div_iff₀ hD (by norm_num)]
  have : gh * 10000000000000000000000000000000000000000 ≤ 1115241285776852562700992710711393644058907950 * DG := by
    decide +kernel
  exact_mod_cast this

theorem gl_pos : 0 < ((gl : ℝ) / DG) := by
  have hD : (0 : ℤ) < DG := by decide +kernel
  have hg : (0 : ℤ) < gl := by decide +kernel
  have : (0 : ℝ) < (DG : ℝ) := by exact_mod_cast hD
  have : (0 : ℝ) < (gl : ℝ) := by exact_mod_cast hg
  positivity

theorem lK_eq : (lK : ℝ) = 56110 := by
  have : lK = 56110 := rfl
  rw [this]; norm_num

theorem sb_eq : Sb Pe = 5089336279389554674444217 / 1208925819614629174706176 := by
  rw [Sb, show Pe.sbar = (5089336279389554674444217, 1208925819614629174706176) from rfl]
  push_cast
  rfl

/-- **`σ s₀ ≤ S̄`** for every `γ ≤ gh / 2^4000` (`s₀ = γ / lK`). -/
theorem gap {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ (gh : ℝ) / DG) : (1 + √5 / 2) * (γ / lK) ≤ Sb Pe := by
  rw [sb_eq, lK_eq]
  have h1 := sqrt5_le
  have h2 := hγ.trans gh_le
  have hr : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  have h3 : (1 + √5 / 2) * (γ / 56110) ≤ (1 + (22360679774997896964091736687312762354408 / 10000000000000000000000000000000000000000) / 2) *
      ((1115241285776852562700992710711393644058907950 / 10000000000000000000000000000000000000000) / 56110) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  refine h3.trans ?_
  norm_num

/-- **dodindod, `s* = s₀`**: the lower bound, and the equality from one feasible point of the LP at `σ s₀`. -/
theorem dodindod_eq : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    (∀ s : ℝ, 0 ≤ s → Fits dod dod 2 s → γ / lK ≤ s) ∧
    ((∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
        R t ((1 + √5 / 2) * (γ / lK))) → IsMinEdge dod dod 2 (γ / lK)) := by
  obtain ⟨γ, hγ, hf, hnear⟩ := DodDodNearSMain.near_eq_s
  have hwf := wf_of_ok wf_ok
  obtain ⟨hA, hAV, hVA⟩ := piece_of hwf dod_ok piece_ok
  obtain ⟨hCin, hCout⟩ := cont_of hwf dod_ok dod_eq_H cont_ok
  rw [hσ] at hCin hCout
  have hγ0 : 0 < γ := gl_pos.trans_le hγ.1
  have hl : (0 : ℝ) < lK := by rw [lK_eq]; norm_num
  have hs0 : 0 < γ / lK := div_pos hγ0 hl
  have hσ0 : (0 : ℝ) < 1 + √5 / 2 := by positivity
  have hK : dod = convexHull ℝ dodCert.Vs := by rw [dod_Vs]; rfl
  have hg := gap hγ0.le hγ.2
  refine ⟨γ, hγ, hf, fun s hs hfit => ?_, fun hup => ?_⟩
  · exact le_of_fits_far_near P1k.DodDodEq.consts_ok P1k.DodDodEq.bridge_ok P1k.DodDodEq.far_eq hσ0
      (fun hc hu _ _ h => hnear hc hu h) hg hK hA hAV hVA hCin hs hfit
  · exact isMinEdge_of_far_near P1k.DodDodEq.consts_ok P1k.DodDodEq.bridge_ok P1k.DodDodEq.far_eq hσ0
      hs0 (fun hc hu _ _ h => hnear hc hu h) hg hup hK hA hAV hVA hCin hCout (nsym_of hwf nsym_ok)

end

#assert_std_axioms PackLean.A12.Test.DodDodMain.dodindod_eq

end PackLean.A12.Test.DodDodMain
