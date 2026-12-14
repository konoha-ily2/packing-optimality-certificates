import PackLean.NS5L.ApPt
import PackLean.NS5L.ApUpper

/-!
# NS5L 段 3：反角柱の表の部品（2026-12-04）

`csOf`：`TrigTab n`（`10⁴ cos(2πk/n)`・`10⁴ sin(2πk/n)` の挟み込み、`PtOk.lean`）から `apPtOk` の
`cos(jπ/m)`・`sin(jπ/m)` の表（`n = 2m`）。`hcs_of_trig` がその仮定の受け渡し。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

/-- `TrigTab` の表から `apPtOk` の表。 -/
def csOf {n : ℕ} (cl cu sl su : Fin n → ℤ) : List (Iv × Iv) :=
  List.ofFn fun k => (⟨cl k, cu k⟩, ⟨sl k, su k⟩)

noncomputable section

theorem hcs_of_trig {m n : ℕ} (hm : 0 < m) (hn : n = 2 * m) {cl cu sl su : Fin n → ℤ}
    (ht : TrigTab n cl cu sl su) :
    ∀ j < 2 * m, IvMem (((10000 : ℤ) : ℝ) * cos (π * j / m)) ((csOf cl cu sl su).getD j ivZ2).1 ∧
      IvMem (((10000 : ℤ) : ℝ) * sin (π * j / m)) ((csOf cl cu sl su).getD j ivZ2).2 := by
  intro j hj
  have hjn : j < n := by omega
  have hg : (csOf cl cu sl su).getD j ivZ2 =
      (⟨cl ⟨j, hjn⟩, cu ⟨j, hjn⟩⟩, ⟨sl ⟨j, hjn⟩, su ⟨j, hjn⟩⟩) := by
    simp [csOf, List.getD_eq_getElem?_getD, hjn]
  rw [hg]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hang : 2 * π * (((⟨j, hjn⟩ : Fin n) : ℕ) : ℝ) / (n : ℝ) = π * j / m := by
    subst hn; push_cast; field_simp
  obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := ht ⟨j, hjn⟩
  rw [hang] at c1 c2 s1 s2
  exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

end

end PackLean.NS5L
