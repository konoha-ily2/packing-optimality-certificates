import PackLean.NS5L.Centre

/-!
# NS5Lpn：中心の補題を n 個へ（台地の下界の部品、2026-12-06）

`Centre.not_fitsWith_two_of_centre` を `2 ≤ n` 個へ。設計：`plan/NS5L_design.md` 27.5 の 1。
-/

namespace PackLean.NS5L

open PackLean.Formal
open scoped Pointwise

/-- **共通点の補題（n 個）。** 入るどの置き方でも中心 0 が置いた駒の内部にあれば、`2 ≤ n` 個は入らない。 -/
theorem not_fitsWith_of_centre {G : Set Motion} {K C : Set E3} {s : ℝ}
    (h : ∀ g ∈ G, g '' K ⊆ s • C → (0 : E3) ∈ interior (g '' K)) {n : ℕ} (hn : 2 ≤ n) :
    ¬ FitsWith G K C n s :=
  fun hf => not_fitsWith_two_of_centre h (hf.of_le hn)

/-- 回転＋並進だけの `Fits` 版。 -/
theorem not_fits_of_centre {K C : Set E3} {s : ℝ}
    (h : ∀ g : Motion, IsProper g → g '' K ⊆ s • C → (0 : E3) ∈ interior (g '' K))
    {n : ℕ} (hn : 2 ≤ n) : ¬ Fits K C n s :=
  not_fitsWith_of_centre (G := {g | IsProper g}) (fun g hg => h g hg) hn

end PackLean.NS5L
