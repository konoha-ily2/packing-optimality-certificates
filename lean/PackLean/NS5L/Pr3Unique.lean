import PackLean.NS5L.Pr3Main

/-!
# NS5L: the root of `p3l3Poly` in `[2.67509, 2.67510]` is unique (2026-12-13)

`p3l3Poly` is strictly increasing on the interval: in the derivative every term with a positive coefficient
is bounded below at the left end and every term with a negative coefficient above at the right end.
With `pr3l3incub_n02` this determines the minimal edge as a number: it is *the* root of `p3l3Poly` in the
interval.  That the root is the largest real root, and that `p3l3Poly` is irreducible, is not shown here.
-/

namespace PackLean.NS5L

open PackLean.Formal

theorem p3l3Poly_hasDerivAt (s : ℝ) : HasDerivAt p3l3Poly
    (36922775409 * (16 * s ^ 15) - 1469419328832 * (14 * s ^ 13) + 24279313097620 * (12 * s ^ 11)
      - 216509009778208 * (10 * s ^ 9) + 1134014707688278 * (8 * s ^ 7) - 3540332536407936 * (6 * s ^ 5)
      + 6309122517499572 * (4 * s ^ 3) - 5684741710289568 * (2 * s)) s := by
  have h (n : ℕ) (c : ℝ) : HasDerivAt (fun x : ℝ => c * x ^ n) (c * (n * s ^ (n - 1))) s :=
    (hasDerivAt_pow n s).const_mul c
  have H := (((((((((h 16 36922775409).sub (h 14 1469419328832)).add (h 12 24279313097620)).sub
    (h 10 216509009778208)).add (h 8 1134014707688278)).sub (h 6 3540332536407936)).add
    (h 4 6309122517499572)).sub (h 2 5684741710289568)).add_const (1853020188851841 : ℝ))
  exact H.congr_deriv (by norm_num)

theorem p3l3Poly_strictMonoOn :
    StrictMonoOn p3l3Poly (Set.Icc (267509 / 100000 : ℝ) (267510 / 100000)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s _ => (p3l3Poly_hasDerivAt s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(p3l3Poly_hasDerivAt s).deriv]
  have h0 : (0 : ℝ) ≤ s := by linarith [hs.1]
  have l (n : ℕ) : (267509 / 100000 : ℝ) ^ n ≤ s ^ n := pow_le_pow_left₀ (by norm_num) hs.1.le n
  have u (n : ℕ) : s ^ n ≤ (267510 / 100000 : ℝ) ^ n := pow_le_pow_left₀ h0 hs.2.le n
  have l15 := l 15
  have u13 := u 13
  have l11 := l 11
  have u9 := u 9
  have l7 := l 7
  have u5 := u 5
  have l3 := l 3
  have u1 := hs.2
  norm_num at l15 u13 l11 u9 l7 u5 l3 u1
  linarith

/-- `p3l3Poly` has at most one root in `[2.67509, 2.67510]`. -/
theorem p3l3Poly_root_unique {s t : ℝ} (hs : 267509 / 100000 ≤ s) (hs' : s ≤ 267510 / 100000)
    (ht : 267509 / 100000 ≤ t) (ht' : t ≤ 267510 / 100000) (h0 : p3l3Poly s = 0) (h1 : p3l3Poly t = 0) :
    s = t :=
  p3l3Poly_strictMonoOn.injOn ⟨hs, hs'⟩ ⟨ht, ht'⟩ (h0.trans h1.symm)

/-- **pr3l3 as a number.** `p3l3Poly` has exactly one root in `[2.67509, 2.67510]`, and whatever number `s`
is that root, `s` is the minimal edge of the cube for two prisms `prism 3 3`, with rotations only. -/
theorem pr3l3incub_n02_unique :
    (∃! s : ℝ, 267509 / 100000 ≤ s ∧ s ≤ 267510 / 100000 ∧ p3l3Poly s = 0) ∧
    ∀ s : ℝ, 267509 / 100000 ≤ s → s ≤ 267510 / 100000 → p3l3Poly s = 0 →
      IsMinEdge (prism 3 3) cube 2 s := by
  obtain ⟨t, a, b, hp, hm⟩ := pr3l3incub_n02_holds
  refine ⟨⟨t, ⟨a, b, hp⟩, fun s hs => p3l3Poly_root_unique hs.1 hs.2.1 a b hs.2.2 hp⟩, fun s h1 h2 h3 => ?_⟩
  rw [p3l3Poly_root_unique h1 h2 a b h3 hp]
  exact hm

end PackLean.NS5L

#print axioms PackLean.NS5L.p3l3Poly_root_unique
#print axioms PackLean.NS5L.pr3l3incub_n02_unique
