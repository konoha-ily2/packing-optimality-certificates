import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

namespace PackLean.TS1

/- Removing a rightmost interval leaves all the others to its left.  No
   separation of the closed intervals is needed: touching endpoints are allowed. -/
private theorem short_intervals_aux {n : ℕ} {a L : ℝ}
    (x : Fin n → ℝ) (hlo : ∀ i, a ≤ x i)
    (hd : ∀ i j, i ≠ j → Disjoint (Set.Ioo (x i) (x i + L)) (Set.Ioo (x j) (x j + L)))
    (S : Finset (Fin n)) :
    ∀ b : ℝ, a ≤ b → (∀ i ∈ S, x i + L ≤ b) → (S.card : ℝ) * L ≤ b - a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro b hab hhi
    by_cases hs : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := S.exists_max_image x hs
      have hprev : ∀ j ∈ S.erase i, x j + L ≤ x i := by
        intro j hj
        obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
        have hle := hmax j hj'
        by_contra! hgt
        obtain ⟨y, hy₁, hy₂⟩ := exists_between hgt
        have hyj : y ∈ Set.Ioo (x j) (x j + L) := ⟨hle.trans_lt hy₁, hy₂⟩
        have hyi : y ∈ Set.Ioo (x i) (x i + L) := ⟨hy₁, by linarith⟩
        exact Set.disjoint_left.mp (hd j i hne) hyj hyi
      have ht := ih (S.erase i) (Finset.erase_ssubset hi) (x i) (hlo i) hprev
      have hc : (S.card : ℝ) = ((S.erase i).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_erase_add_one hi).symm
      rw [hc, add_mul, one_mul]
      linarith [hhi i hi]
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using sub_nonneg.mpr hab

/-- Count pairwise disjoint open intervals of common length in a closed segment. -/
theorem cyl8_short_intervals {n : ℕ} {ρ L : ℝ} (hρ : 0 < ρ) (_hL : 0 < L)
    (x : Fin n → ℝ) (hlo : ∀ i, -ρ ≤ x i) (hhi : ∀ i, x i + L ≤ ρ)
    (hd : ∀ i j, i ≠ j → Disjoint (Set.Ioo (x i) (x i + L)) (Set.Ioo (x j) (x j + L))) :
    (n : ℝ) * L ≤ 2 * ρ := by
  have h := short_intervals_aux x hlo hd Finset.univ ρ (by linarith) (fun i _ => hhi i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  linarith

/-- Version for centres of axial slices. -/
theorem cyl8_short_centered_intervals {n : ℕ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (x : Fin n → ℝ) (hb : ∀ i, |x i| + L / 2 ≤ ρ)
    (hd : ∀ i j, i ≠ j →
      Disjoint (Set.Ioo (x i - L / 2) (x i + L / 2))
               (Set.Ioo (x j - L / 2) (x j + L / 2))) :
    (n : ℝ) * L ≤ 2 * ρ := by
  apply cyl8_short_intervals hρ hL (fun i => x i - L / 2)
  · intro i
    linarith [hb i, neg_le_abs (x i)]
  · intro i
    linarith [hb i, le_abs_self (x i)]
  · intro i j hij
    rw [show x i - L / 2 + L = x i + L / 2 by linarith,
        show x j - L / 2 + L = x j + L / 2 by linarith]
    exact hd i j hij

#print axioms cyl8_short_intervals
#print axioms cyl8_short_centered_intervals

end PackLean.TS1
