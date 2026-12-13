import PackLean.A12.Test.CubDodNearAll
import PackLean.A12.Test.CubDodK
import PackLean.A12.Test.CubDodNearPe

/-!
# A12 stage 4: **the near region of cubindod at the exact centre** (one theorem)

`γ` a root of the degree-32 `f` (`f6_cubindod_minpoly`) in `[gl, gh] / 2^4000`, `S₀ = (2 + √5)/2 · γ = φ³/2 · γ`.
Every feasible `(R, t, S)` with `R` a point of chart 0 in the local cube `|u i| ≤ ρ₀` has `S₀ ≤ S`.
From the 24 leaves (`CubDodNearAll.near_run`), the `K` facts (`CubDodK.kside`) and `nearX_main`
(`CubDodNearPe.near_of`).  Joining it with the far region (`P1k.CubDodEq.far_eq`) and the upper bound is F10 (A13).
-/

namespace PackLean.A12.Test.CubDodNearMain
open PackLean.A12 PackLean.A12.Test PackLean.A12.Test.CubDodKD
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.P1k.CubDodEq.PEq (Pe)

theorem near_eq : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∀ {R : M3} {u : Fin 3 → ℝ}, Charts.ChartPt R Pe.rden 0 u → (∀ i, |u i| ≤ Pe.r0) →
      ∀ {t : E3} {S : ℝ}, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe) R t S →
        (2 + √5) / 2 * γ ≤ S := by
  obtain ⟨γ, hγ, hf, pst, hq, hs, hez⟩ := CubDodK.kside
  exact ⟨γ, hγ, hf, fun hc hu _ _ hLP =>
    CubDodNearPe.near_of CubDodNearAll.near_run hq hs hez hc hu hLP⟩

#assert_std_axioms PackLean.A12.Test.CubDodNearMain.near_eq

end PackLean.A12.Test.CubDodNearMain
