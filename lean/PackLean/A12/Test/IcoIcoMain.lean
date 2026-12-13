import PackLean.A12.Main
import PackLean.A12.Test.IcoIcoNearSMain
import PackLean.P1k.IcoIcoEq
import PackLean.Formal.CaseBridge
import PackLean.Formal.PolytopeSolids
import PackLean.Formal.Cases.IcoIco

/-!
# A14 stage 3 (2026-12-08): **icoinico, `s* = s₀`** — the exact lower bound, and the equality from one feasible point

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic degree-48 `Pf`
(`f6_icoinico_poly` rescaled by `γ = lK · s₀`, `lK = 2437548`) in `[gl, gh] / 2^4000`, `s₀ = γ / lK`.  The container
`ico` is `{y | NC j · y ≤ σ}` with `σ = (3 + √5)/4`, so the near region (`IcoIcoNearSMain.near_eq_s`,
`S₀ = ((3 + √5)/4) · (γ / lK)`) is `σ s₀ ≤ S`.

* **`icoinico_eq`**: there is such a `γ` with
  * (lower) two icosahedra fit in `s • ico` only if `γ / lK ≤ s`: the far region `P1k.IcoIcoEq.far_eq`, the near
    region `near_eq_s` and `σ s₀ ≤ S̄` (`gap`), through `A12.Main.le_of_fits_far_near`;
  * (equality) if the LP of `Pe` has a feasible point at `S = σ s₀`, then `IsMinEdge ico ico 2 (γ / lK)`
    (`A12.Main.isMinEdge_of_far_near`).  The feasible point (the exact upper bound) is `IcoIcoUp`.
-/

namespace PackLean.A12.Test.IcoIcoMain

open PackLean.A12 PackLean.A12.Main PackLean.A12.Test PackLean.A12.Test.IcoIcoKD
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot icoCert ico_ok ico_Vs ico_eq_H fval_five)
open PackLean.Formal.CaseBridge (pieceOk contOk piece_of cont_of)
open PackLean.Formal.Cases.IcoIco (esK pA dA piV psF esC esP kC dk piN)
open PackLean.P1k.IcoIcoEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem piece_ok : pieceOk Pe icoCert esK pA dA piV = true := by decide +kernel
theorem cont_ok : contOk Pe icoCert psF esC esP kC dk piN = true := by decide +kernel
theorem wf_ok : wfOk Pe = true := by decide +kernel
theorem nsym_ok : nsymOk Pe = true := by decide +kernel

/-- `σ = (3 + √5)/4` (`Cases.IcoIco.hσ` gives it as `(3 − √5)(7 + 3√5)/8`). -/
theorem hσ : fval psF kC / dk * icoCert.D = (3 + √5) / 4 := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [PackLean.Formal.Cases.IcoIco.hσ]
  linear_combination (-3 / 8 : ℝ) * hs

theorem sqrt5_le : √5 ≤ 22360679774997896964091736687312762354408 / 10000000000000000000000000000000000000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem gh_le : ((gh : ℝ) / DG) ≤ 47851164680200968473156750066291774501014109961 / 10000000000000000000000000000000000000000 := by
  have hD : (0 : ℝ) < (DG : ℝ) := by
    have : (0 : ℤ) < DG := by decide +kernel
    exact_mod_cast this
  rw [div_le_div_iff₀ hD (by norm_num)]
  have : gh * 10000000000000000000000000000000000000000 ≤ 47851164680200968473156750066291774501014109961 * DG := by
    decide +kernel
  exact_mod_cast this

theorem gl_pos : 0 < ((gl : ℝ) / DG) := by
  have hD : (0 : ℤ) < DG := by decide +kernel
  have hg : (0 : ℤ) < gl := by decide +kernel
  have : (0 : ℝ) < (DG : ℝ) := by exact_mod_cast hD
  have : (0 : ℝ) < (gl : ℝ) := by exact_mod_cast hg
  positivity

theorem lK_eq : (lK : ℝ) = 2437548 := by
  have : lK = 2437548 := rfl
  rw [this]; norm_num

theorem sb_eq : Sb Pe = 3106592391216604652815971 / 1208925819614629174706176 := by
  rw [Sb, show Pe.sbar = (3106592391216604652815971, 1208925819614629174706176) from rfl]
  push_cast
  rfl

/-- **`σ s₀ ≤ S̄`** for every `γ ≤ gh / 2^4000` (`s₀ = γ / lK`). -/
theorem gap {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ (gh : ℝ) / DG) : ((3 + √5) / 4) * (γ / lK) ≤ Sb Pe := by
  rw [sb_eq, lK_eq]
  have h1 := sqrt5_le
  have h2 := hγ.trans gh_le
  have hr : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  have h3 : ((3 + √5) / 4) * (γ / 2437548) ≤ ((3 + 22360679774997896964091736687312762354408 / 10000000000000000000000000000000000000000) / 4) *
      ((47851164680200968473156750066291774501014109961 / 10000000000000000000000000000000000000000) / 2437548) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  refine h3.trans ?_
  norm_num

/-- **icoinico, `s* = s₀`**: the lower bound, and the equality from one feasible point of the LP at `σ s₀`. -/
theorem icoinico_eq : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    (∀ s : ℝ, 0 ≤ s → Fits ico ico 2 s → γ / lK ≤ s) ∧
    ((∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
        R t (((3 + √5) / 4) * (γ / lK))) → IsMinEdge ico ico 2 (γ / lK)) := by
  obtain ⟨γ, hγ, hf, hnear⟩ := IcoIcoNearSMain.near_eq_s
  have hwf := wf_of_ok wf_ok
  obtain ⟨hA, hAV, hVA⟩ := piece_of hwf ico_ok piece_ok
  obtain ⟨hCin, hCout⟩ := cont_of hwf ico_ok ico_eq_H cont_ok
  rw [hσ] at hCin hCout
  have hγ0 : 0 < γ := gl_pos.trans_le hγ.1
  have hl : (0 : ℝ) < lK := by rw [lK_eq]; norm_num
  have hs0 : 0 < γ / lK := div_pos hγ0 hl
  have hσ0 : (0 : ℝ) < (3 + √5) / 4 := by positivity
  have hK : ico = convexHull ℝ icoCert.Vs := by rw [ico_Vs]; rfl
  have hg := gap hγ0.le hγ.2
  refine ⟨γ, hγ, hf, fun s hs hfit => ?_, fun hup => ?_⟩
  · exact le_of_fits_far_near P1k.IcoIcoEq.consts_ok P1k.IcoIcoEq.bridge_ok P1k.IcoIcoEq.far_eq hσ0
      (fun hc hu _ _ h => hnear hc hu h) hg hK hA hAV hVA hCin hs hfit
  · exact isMinEdge_of_far_near P1k.IcoIcoEq.consts_ok P1k.IcoIcoEq.bridge_ok P1k.IcoIcoEq.far_eq hσ0
      hs0 (fun hc hu _ _ h => hnear hc hu h) hg hup hK hA hAV hVA hCin hCout (nsym_of hwf nsym_ok)

end

#assert_std_axioms PackLean.A12.Test.IcoIcoMain.icoinico_eq

end PackLean.A12.Test.IcoIcoMain
