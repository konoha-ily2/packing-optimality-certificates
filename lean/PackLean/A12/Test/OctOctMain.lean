import PackLean.A12.Main
import PackLean.A12.Test.OctOctNearSMain
import PackLean.P1k.OctOctEq
import PackLean.Formal.CaseBridge
import PackLean.Formal.PolytopeSolids

/-!
# A14 (F10, 2026-12-07): **octinoct, `s* = s₀`** — the exact lower bound, and the equality from one feasible point

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic degree-20 `Pf`
(`f6_octinoct_poly` rescaled by `γ = lK · s₀`, `lK = 12`) in `[gl, gh] / 2^4000`, `s₀ = γ / lK`.  The container
`oct` is `{y | NC j · y ≤ σ}` with `σ = √2/2`, so the near region (`OctOctNearSMain.near_eq_s`,
`S₀ = √2/2 · (γ / lK)`) is `σ s₀ ≤ S`.

* **`octinoct_eq`**: there is such a `γ` with
  * (lower) two octahedra fit in `s • oct` only if `γ / lK ≤ s`: the far region `P1k.OctOctEq.far_eq`, the near
    region `near_eq_s` and `σ s₀ ≤ S̄` (`gap`), through `A12.Main.le_of_fits_far_near`;
  * (equality) if the LP of `Pe` has a feasible point at `S = σ s₀`, then `IsMinEdge oct oct 2 (γ / lK)`
    (`A12.Main.isMinEdge_of_far_near`).  The feasible point (the exact upper bound) is the next stage.
-/

namespace PackLean.A12.Test.OctOctMain

open PackLean.A12 PackLean.A12.Main PackLean.A12.Test PackLean.A12.Test.OctOctKD
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot octCert oct_ok oct_Vs oct_eq_H fval_sqrt2)
open PackLean.Formal.CaseBridge (pieceOk contOk piece_of cont_of)
open PackLean.Formal.Cases.OctOct (esK pA dA piV psF esC esP kC dk piN)
open PackLean.P1k.OctOctEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem piece_ok : pieceOk Pe octCert esK pA dA piV = true := by decide +kernel
theorem cont_ok : contOk Pe octCert psF esC esP kC dk piN = true := by decide +kernel
theorem wf_ok : wfOk Pe = true := by decide +kernel
theorem nsym_ok : nsymOk Pe = true := by decide +kernel

/-- `σ = √2/2`. -/
theorem hσ : fval psF kC / dk * octCert.D = √2 / 2 := by
  have h1 : psF = [2] := rfl
  have h2 : kC = [0, 1] := rfl
  have h3 : dk = 1 := rfl
  have h4 : octCert.ps = [2] := rfl
  have h5 : octCert.off = [1, 0] := rfl
  have h6 : octCert.doff = 2 := rfl
  rw [Polytope.Cert.D, h1, h2, h3, h4, h5, h6, fval_sqrt2, fval_sqrt2]
  push_cast
  ring

theorem sqrt2_le : √2 ≤ 1414213562373095048801688724210 / 1000000000000000000000000000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem gh_le : ((gh : ℝ) / DG) ≤ 23197434973927204331651959781418 / 1000000000000000000000000000000 := by
  have hD : (0 : ℝ) < (DG : ℝ) := by
    have : (0 : ℤ) < DG := by decide +kernel
    exact_mod_cast this
  rw [div_le_div_iff₀ hD (by norm_num)]
  have : gh * 1000000000000000000000000000000 ≤ 23197434973927204331651959781418 * DG := by
    decide +kernel
  exact_mod_cast this

theorem gl_pos : 0 < ((gl : ℝ) / DG) := by
  have hD : (0 : ℤ) < DG := by decide +kernel
  have hg : (0 : ℤ) < gl := by decide +kernel
  have : (0 : ℝ) < (DG : ℝ) := by exact_mod_cast hD
  have : (0 : ℝ) < (gl : ℝ) := by exact_mod_cast hg
  positivity

theorem lK_eq : (lK : ℝ) = 12 := by
  have : lK = 12 := rfl
  rw [this]; norm_num

theorem sb_eq : Sb Pe = 826253628251913620844135 / 604462909807314587353088 := by
  rw [Sb, show Pe.sbar = (826253628251913620844135, 604462909807314587353088) from rfl]
  push_cast
  rfl

/-- **`σ s₀ ≤ S̄`** for every `γ ≤ gh / 2^4000` (`s₀ = γ / lK`). -/
theorem gap {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ (gh : ℝ) / DG) : √2 / 2 * (γ / lK) ≤ Sb Pe := by
  rw [sb_eq, lK_eq]
  have h1 := sqrt2_le
  have h2 := hγ.trans gh_le
  have hr : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h3 : √2 / 2 * (γ / 12) ≤ (1414213562373095048801688724210 / 1000000000000000000000000000000) / 2 *
      ((23197434973927204331651959781418 / 1000000000000000000000000000000) / 12) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  refine h3.trans ?_
  norm_num

/-- **octinoct, `s* = s₀`**: the lower bound, and the equality from one feasible point of the LP at `σ s₀`. -/
theorem octinoct_eq : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    (∀ s : ℝ, 0 ≤ s → Fits oct oct 2 s → γ / lK ≤ s) ∧
    ((∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
        R t (√2 / 2 * (γ / lK))) → IsMinEdge oct oct 2 (γ / lK)) := by
  obtain ⟨γ, hγ, hf, hnear⟩ := OctOctNearSMain.near_eq_s
  have hwf := wf_of_ok wf_ok
  obtain ⟨hA, hAV, hVA⟩ := piece_of hwf oct_ok piece_ok
  obtain ⟨hCin, hCout⟩ := cont_of hwf oct_ok oct_eq_H cont_ok
  rw [hσ] at hCin hCout
  have hγ0 : 0 < γ := gl_pos.trans_le hγ.1
  have hl : (0 : ℝ) < lK := by rw [lK_eq]; norm_num
  have hs0 : 0 < γ / lK := div_pos hγ0 hl
  have hσ0 : (0 : ℝ) < √2 / 2 := by positivity
  have hK : oct = convexHull ℝ octCert.Vs := by rw [oct_Vs]; rfl
  have hg := gap hγ0.le hγ.2
  refine ⟨γ, hγ, hf, fun s hs hfit => ?_, fun hup => ?_⟩
  · exact le_of_fits_far_near P1k.OctOctEq.consts_ok P1k.OctOctEq.bridge_ok P1k.OctOctEq.far_eq hσ0
      (fun hc hu _ _ h => hnear hc hu h) hg hK hA hAV hVA hCin hs hfit
  · exact isMinEdge_of_far_near P1k.OctOctEq.consts_ok P1k.OctOctEq.bridge_ok P1k.OctOctEq.far_eq hσ0
      hs0 (fun hc hu _ _ h => hnear hc hu h) hg hup hK hA hAV hVA hCin hCout (nsym_of hwf nsym_ok)

end

#assert_std_axioms PackLean.A12.Test.OctOctMain.octinoct_eq

end PackLean.A12.Test.OctOctMain
