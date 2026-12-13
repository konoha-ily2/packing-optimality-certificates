import PackLean.A12.Brk

/-!
# A12 F4: `L = K[y]/(y² − D)` as a coefficient meaning (`QS : CSem`), its sign and its zero test

Design: `plan/A12_design.md` §5 F4 with the review A12r (W2: signs are `Option Int`; C1: the sign rule needs
`D > 0`).  An element of `L` is `u ++ v` (`u v` good in `K`, both of length `nK`) with value `u + √D · v`.

* `QS K nK D`: the product `(u₁u₂ + D v₁v₂, u₁v₂ + u₂v₁)`; needs only `0 ≤ val D` and `K.good D`.
* `qsgn sgnK D u v`: the rule of `Tower.sgn` (sign of `u` if `v = 0`, of `v` if `u = 0`, the common sign, else
  `sgn u · sgn (u² − D v²)`), `none` as soon as a sign it needs is `none`.  **`qsgn_spec`** (`0 < val D`).
* `qzero`: `u = v = 0`, or `u² − D v² = 0` and `u − √D v ≠ 0` (design M3).  **`qzero_spec`**.
* `QS` is again a `CSem`, so `QS (QS K …) …` and `qsgn (qsgn …)` stack (the sign of the inner level is `qsgn`).
-/

namespace PackLean.A12

open PackLean.D28 (FE fadd fsmul)
open PackLean.A9q.PolySemT (CSem)
open PackLean.A9q.Tower (SignOk comb comb_spec)

section
variable (K : CSem) (nK : ℕ)

/-- The two halves of an element of `L`. -/
def qfst (a : FE) : FE := a.take nK
def qsnd (a : FE) : FE := a.drop nK

theorem fadd_append {x y x' y' : FE} (h : x.length = x'.length) :
    fadd (x ++ y) (x' ++ y') = fadd x x' ++ fadd y y' := by
  simp only [fadd]; exact List.zipWith_append h

theorem qfst_append {u v : FE} (hu : u.length = nK) : qfst nK (u ++ v) = u := List.take_left' hu
theorem qsnd_append {u v : FE} (hu : u.length = nK) : qsnd nK (u ++ v) = v := List.drop_left' hu

theorem qfst_smul (c : ℤ) (a : FE) : qfst nK (fsmul c a) = fsmul c (qfst nK a) := by
  simp [qfst, fsmul, List.map_take]
theorem qsnd_smul (c : ℤ) (a : FE) : qsnd nK (fsmul c a) = fsmul c (qsnd nK a) := by
  simp [qsnd, fsmul, List.map_drop]

/-- The product in `L` (`D` is an element of `K`). -/
def qmul (D : FE) (a b : FE) : FE :=
  let u₁ := qfst nK a; let v₁ := qsnd nK a; let u₂ := qfst nK b; let v₂ := qsnd nK b
  fadd (K.mul u₁ u₂) (K.mul D (K.mul v₁ v₂)) ++ fadd (K.mul u₁ v₂) (K.mul u₂ v₁)

/-- Good elements of `L`: two good halves of length `nK`. -/
def QGood (a : FE) : Prop :=
  (qfst nK a).length = nK ∧ K.good (qfst nK a) ∧ K.good (qsnd nK a) ∧ a = qfst nK a ++ qsnd nK a

end

/-- **`L = K[y]/(y² − D)`** (value `u + √(val D) · v`). -/
noncomputable def QS (K : CSem) (nK : ℕ) (hlen : ∀ {a}, K.good a → a.length = nK) (D : FE) (hDg : K.good D)
    (hD : 0 ≤ K.val D) : CSem where
  val a := K.val (qfst nK a) + √(K.val D) * K.val (qsnd nK a)
  good := QGood K nK
  mul := qmul K nK D
  zero := K.zero ++ K.zero
  val_add := by
    intro a b ha hb
    obtain ⟨la, ga1, ga2, ea⟩ := ha
    obtain ⟨lb, gb1, gb2, eb⟩ := hb
    have e : fadd a b = fadd (qfst nK a) (qfst nK b) ++ fadd (qsnd nK a) (qsnd nK b) := by
      conv_lhs => rw [ea, eb]
      exact fadd_append (la.trans lb.symm)
    have l1 : (fadd (qfst nK a) (qfst nK b)).length = nK := by simp [fadd, la, lb]
    rw [e, qfst_append nK l1, qsnd_append nK l1, K.val_add ga1 gb1, K.val_add ga2 gb2]
    ring
  good_add := by
    intro a b ha hb
    obtain ⟨la, ga1, ga2, ea⟩ := ha
    obtain ⟨lb, gb1, gb2, eb⟩ := hb
    have e : fadd a b = fadd (qfst nK a) (qfst nK b) ++ fadd (qsnd nK a) (qsnd nK b) := by
      conv_lhs => rw [ea, eb]
      exact fadd_append (la.trans lb.symm)
    have l1 : (fadd (qfst nK a) (qfst nK b)).length = nK := by simp [fadd, la, lb]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · rw [qfst_append nK l1]; exact l1
    · rw [qfst_append nK l1]; exact K.good_add ga1 gb1
    · rw [qsnd_append nK l1]; exact K.good_add ga2 gb2
    · rw [qfst_append nK l1, qsnd_append nK l1]
  val_smul := by
    intro c a
    rw [qfst_smul, qsnd_smul, K.val_smul, K.val_smul]; ring
  good_smul := by
    intro c a ha
    obtain ⟨la, ga1, ga2, ea⟩ := ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qfst_smul]; simp [fsmul, la]
    · rw [qfst_smul]; exact K.good_smul c ga1
    · rw [qsnd_smul]; exact K.good_smul c ga2
    · rw [qfst_smul, qsnd_smul]; conv_lhs => rw [ea]
      simp [fsmul]
  val_mul := by
    intro a b ha hb
    obtain ⟨la, ga1, ga2, ea⟩ := ha
    obtain ⟨lb, gb1, gb2, eb⟩ := hb
    simp only [qmul]
    have g1 := K.good_add (K.good_mul ga1 gb1) (K.good_mul hDg (K.good_mul ga2 gb2))
    have l1 := hlen g1
    rw [qfst_append nK l1, qsnd_append nK l1,
      K.val_add (K.good_mul ga1 gb1) (K.good_mul hDg (K.good_mul ga2 gb2)),
      K.val_add (K.good_mul ga1 gb2) (K.good_mul gb1 ga2),
      K.val_mul ga1 gb1, K.val_mul hDg (K.good_mul ga2 gb2), K.val_mul ga2 gb2,
      K.val_mul ga1 gb2, K.val_mul gb1 ga2]
    have hs : √(K.val D) * √(K.val D) = K.val D := Real.mul_self_sqrt hD
    linear_combination (-(K.val (qsnd nK a) * K.val (qsnd nK b))) * hs
  good_mul := by
    intro a b ha hb
    obtain ⟨la, ga1, ga2, ea⟩ := ha
    obtain ⟨lb, gb1, gb2, eb⟩ := hb
    simp only [qmul]
    have g1 := K.good_add (K.good_mul ga1 gb1) (K.good_mul hDg (K.good_mul ga2 gb2))
    have g2 := K.good_add (K.good_mul ga1 gb2) (K.good_mul gb1 ga2)
    have l1 := hlen g1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qfst_append nK l1]; exact l1
    · rw [qfst_append nK l1]; exact g1
    · rw [qsnd_append nK l1]; exact g2
    · rw [qfst_append nK l1, qsnd_append nK l1]
  val_zero := by
    have l := hlen K.good_zero
    rw [qfst_append nK l, qsnd_append nK l, K.val_zero]; ring
  good_zero := by
    have l := hlen K.good_zero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qfst_append nK l]; exact l
    · rw [qfst_append nK l]; exact K.good_zero
    · rw [qsnd_append nK l]; exact K.good_zero
    · rw [qfst_append nK l, qsnd_append nK l]

section
variable {K : CSem} {nK : ℕ} {hlen : ∀ {a}, K.good a → a.length = nK} {D : FE} {hDg : K.good D}
  {hD : 0 ≤ K.val D}

theorem QS_val_append {u v : FE} (hu : u.length = nK) :
    (QS K nK hlen D hDg hD).val (u ++ v) = K.val u + √(K.val D) * K.val v := by
  change K.val (qfst nK (u ++ v)) + _ * K.val (qsnd nK (u ++ v)) = _
  rw [qfst_append nK hu, qsnd_append nK hu]

theorem QS_good_append {u v : FE} (hu : K.good u) (hv : K.good v) : (QS K nK hlen D hDg hD).good (u ++ v) := by
  have l := hlen hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [qfst_append nK l]; exact l
  · rw [qfst_append nK l]; exact hu
  · rw [qsnd_append nK l]; exact hv
  · rw [qfst_append nK l, qsnd_append nK l]

end

/-! ## The sign and the zero test -/

/-- `u² − D v²` (in `K`). -/
def qnorm (Kmul : FE → FE → FE) (D u v : FE) : FE := fadd (Kmul u u) (fsmul (-1) (Kmul D (Kmul v v)))

/-- The sign of `u + √D v`, when known (W2). -/
def qsgn (Kmul : FE → FE → FE) (sgnK : FE → Option Int) (D u v : FE) : Option Int :=
  match sgnK u, sgnK v with
  | some a, some b =>
    if b = 0 ∨ a = 0 ∨ a = b then some (comb a b 0)
    else (sgnK (qnorm Kmul D u v)).map (comb a b)
  | _, _ => none

/-- `u + √D v = 0`: both halves are zero, or the norm is zero and the conjugate is not (M3). -/
def qzero (Kmul : FE → FE → FE) (zK : FE → Bool) (sgnK : FE → Option Int) (D u v : FE) : Bool :=
  (zK u && zK v) ||
  (zK (qnorm Kmul D u v) && match qsgn Kmul sgnK D u (fsmul (-1) v) with
    | some s => s != 0
    | none => false)

theorem comb_easy {a b c c' : Int} (h : b = 0 ∨ a = 0 ∨ a = b) : comb a b c = comb a b c' := by
  unfold comb
  rcases h with h | h | h
  · simp [h]
  · by_cases hb : b = 0 <;> simp [h, hb]
  · by_cases hb : b = 0 <;> simp [h, hb]

theorem exists_signOk (x : ℝ) : ∃ s, SignOk s x := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact ⟨-1, Or.inr (Or.inr ⟨rfl, h⟩)⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · exact ⟨1, Or.inl ⟨rfl, h⟩⟩

theorem qnorm_val {K : CSem} {D u v : FE} (hDg : K.good D) (hu : K.good u) (hv : K.good v) :
    K.val (qnorm K.mul D u v) = K.val u ^ 2 - K.val v ^ 2 * K.val D := by
  unfold qnorm
  rw [K.val_add (K.good_mul hu hu) (K.good_smul _ (K.good_mul hDg (K.good_mul hv hv))), K.val_smul,
    K.val_mul hu hu, K.val_mul hDg (K.good_mul hv hv), K.val_mul hv hv]
  push_cast; ring

theorem qnorm_good {K : CSem} {D u v : FE} (hDg : K.good D) (hu : K.good u) (hv : K.good v) :
    K.good (qnorm K.mul D u v) :=
  K.good_add (K.good_mul hu hu) (K.good_smul _ (K.good_mul hDg (K.good_mul hv hv)))

/-- **The sign rule of `L`** (C1: needs `0 < val D`). -/
theorem qsgn_spec {K : CSem} {sgnK : FE → Option Int} {D u v : FE} (hDg : K.good D) (hDpos : 0 < K.val D)
    (hK : ∀ {a s}, K.good a → sgnK a = some s → SignOk s (K.val a))
    (hu : K.good u) (hv : K.good v) {s : Int} (h : qsgn K.mul sgnK D u v = some s) :
    SignOk s (K.val u + K.val v * √(K.val D)) := by
  have hr : 0 < √(K.val D) := Real.sqrt_pos.2 hDpos
  have hr2 : √(K.val D) ^ 2 = K.val D := Real.sq_sqrt hDpos.le
  unfold qsgn at h
  split at h
  · rename_i a b ha hb
    have sa := hK hu ha
    have sb := hK hv hb
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨c, hc'⟩ := exists_signOk (K.val u ^ 2 - K.val v ^ 2 * √(K.val D) ^ 2)
      rw [comb_easy (c' := c) hc]
      exact comb_spec hr sa sb hc'
    · obtain ⟨c, hc1, rfl⟩ := Option.map_eq_some_iff.1 h
      have sc := hK (qnorm_good hDg hu hv) hc1
      rw [qnorm_val hDg hu hv, ← hr2] at sc
      exact comb_spec hr sa sb sc
  · simp at h

theorem signOk_ne_zero {s : Int} {x : ℝ} (h : SignOk s x) (hs : s ≠ 0) : x ≠ 0 := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
  · exact h.ne'
  · exact absurd h hs
  · exact h.ne

/-- **The zero test of `L`.** -/
theorem qzero_spec {K : CSem} {zK : FE → Bool} {sgnK : FE → Option Int} {D u v : FE} (hDg : K.good D)
    (hDpos : 0 < K.val D)
    (hz : ∀ {a}, K.good a → zK a = true → K.val a = 0)
    (hK : ∀ {a s}, K.good a → sgnK a = some s → SignOk s (K.val a))
    (hu : K.good u) (hv : K.good v) (h : qzero K.mul zK sgnK D u v = true) :
    K.val u + √(K.val D) * K.val v = 0 := by
  unfold qzero at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hz hu h1, hz hv h2]; ring
  · have hn := hz (qnorm_good hDg hu hv) h1
    rw [qnorm_val hDg hu hv] at hn
    split at h2
    · rename_i s hs
      have hs0 : s ≠ 0 := by simpa using h2
      have hv' := K.good_smul (-1) hv
      have sp := qsgn_spec hDg hDpos hK hu hv' hs
      rw [K.val_smul] at sp
      have hne := signOk_ne_zero sp hs0
      have hr2 : √(K.val D) ^ 2 = K.val D := Real.sq_sqrt hDpos.le
      have key : (K.val u + √(K.val D) * K.val v) * (K.val u + ((-1 : ℤ) : ℝ) * K.val v * √(K.val D)) = 0 := by
        push_cast
        linear_combination hn - (K.val v ^ 2) * hr2
      rcases mul_eq_zero.1 key with h | h
      · exact h
      · exact absurd h hne
    · simp at h2

#assert_std_axioms PackLean.A12.QS PackLean.A12.qsgn_spec PackLean.A12.qzero_spec

end PackLean.A12
