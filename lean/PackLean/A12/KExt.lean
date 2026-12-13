import PackLean.A12.Poly1Sem
import PackLean.A9q.PolySemT

/-!
# A12 F3: `K = ℤ[γ]/(f)` as a coefficient meaning (`KS : CSem`)

Design: `plan/A12_design.md` §5 F3.  A coefficient is a list of `d = deg f` integers (the coordinates in
`1, γ, …, γ^(d-1)`), its value is `upEval a γ`, and the product is `kMul f` (convolution, then reduction by
the monic `f`).  Only `upEval f γ = 0` is used for the values; monicity (`monicOk f`) is used only for the
length of the product (`length_kMul`).  The base ring is `ℤ` (a common denominator is carried outside).
-/

namespace PackLean.A12

open PackLean.D28 (FE fadd fsmul)
open PackLean.A9q.PolySemT (CSem)

/-! ## Lengths -/

theorem length_upAdd : ∀ (a b : UP), (upAdd a b).length = max a.length b.length
  | [], b => by simp [upAdd]
  | _ :: _, [] => by simp [upAdd]
  | x :: a, y :: b => by simp [upAdd, length_upAdd a b, Nat.succ_max_succ]

theorem upAdd_append : ∀ (a b a' b' : UP), a.length = b.length →
    upAdd (a ++ a') (b ++ b') = upAdd a b ++ upAdd a' b'
  | [], [], _, _, _ => by simp [upAdd]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: a, y :: b, a', b', h => by
    simp only [List.cons_append, upAdd, List.cons.injEq, true_and]
    exact upAdd_append a b a' b' (by simpa using h)

theorem length_upPad (d : Nat) (a : UP) : (upPad d a).length = max a.length d := by
  simp [upPad]; omega

/-- The body of `upSubTop` for `a = a' ++ [c]`, `f = f' ++ [1]`: the top cancels. -/
theorem subTop_body (f' a' : UP) (c : Int) (h : f'.length ≤ a'.length) :
    upAdd (a' ++ [c]) (List.replicate (a'.length - f'.length) 0 ++ upSmul (-c) (f' ++ [1])) =
      upAdd a' (List.replicate (a'.length - f'.length) 0 ++ upSmul (-c) f') ++ [0] := by
  have e : List.replicate (a'.length - f'.length) 0 ++ upSmul (-c) (f' ++ [1]) =
      (List.replicate (a'.length - f'.length) 0 ++ upSmul (-c) f') ++ [-c] := by
    simp [upSmul, List.map_append]
  rw [e, upAdd_append _ _ _ _ (by simp [upSmul]; omega)]
  simp [upAdd]

/-- One step of the reduction by a monic `f` shortens a list longer than `deg f` by one. -/
theorem length_subTop {f : UP} (hm : monicOk f = true) (a : UP) :
    (upSubTop f a).length = if a.length ≤ f.length - 1 then a.length else a.length - 1 := by
  simp only [monicOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨hlen, hlast⟩ := hm
  obtain ⟨f', rfl⟩ : ∃ f', f = f' ++ [1] := by
    rcases List.eq_nil_or_concat f with h | ⟨b, y, h⟩
    · subst h; simp at hlen
    · subst h; simp at hlast; exact ⟨b, by simp [hlast]⟩
  rcases List.eq_nil_or_concat a with ha | ⟨a', c, ha⟩
  · subst ha; simp [upSubTop]
  · simp only [List.concat_eq_append] at ha
    subst ha
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    by_cases h1 : a'.length + 1 ≤ f'.length
    · simp only [h1, ↓reduceIte]; unfold upSubTop; simp [h1]
    · simp only [h1, ↓reduceIte]
      have hb := subTop_body f' a' c (by omega)
      unfold upSubTop
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, h1, ↓reduceIte,
        List.getLastD_concat, Nat.add_sub_cancel] at hb ⊢
      rw [hb]
      simp [upSmul, length_upAdd]
      omega

theorem length_subTop_le {f : UP} (hm : monicOk f = true) (a : UP) :
    (upSubTop f a).length ≤ max (f.length - 1) (a.length - 1) := by
  rw [length_subTop hm]; split_ifs <;> omega

theorem length_modMonic {f : UP} (hm : monicOk f = true) (a : UP) :
    (upModMonic f a).length ≤ f.length - 1 := by
  unfold upModMonic
  suffices ∀ (l : List Nat) (b : UP), b.length ≤ max (f.length - 1) l.length →
      (l.foldl (fun b _ => upSubTop f b) b).length ≤ f.length - 1 by
    exact this _ a (by simp)
  intro l
  induction l with
  | nil => intro b hb; simpa using hb
  | cons x l ih =>
    intro b hb
    rw [List.foldl_cons]
    apply ih
    have := length_subTop_le hm b
    simp only [List.length_cons] at hb
    omega

/-- The product in `ℤ[x]/(f)` has length exactly `deg f` when `f` is monic. -/
theorem length_kMul {f : UP} (hm : monicOk f = true) (a b : UP) : (kMul f a b).length = f.length - 1 := by
  rw [kMul, length_upPad]
  have := length_modMonic hm (upMul a b)
  omega

/-! ## The coefficient meaning -/

theorem upEval_zipWith_add : ∀ (a b : UP), a.length = b.length → ∀ t : ℝ,
    upEval (List.zipWith (· + ·) a b) t = upEval a t + upEval b t
  | [], [], _, t => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, t => by
    simp only [List.zipWith_cons_cons, upEval_cons, upEval_zipWith_add a b (by simpa using h) t]
    push_cast; ring

/-- **`K = ℤ[γ]/(f)`**: coefficients are lists of length `deg f`, with value at `γ` (a root of `f`). -/
noncomputable def KS (f : UP) (γ : ℝ) (hf : upEval f γ = 0) (hm : monicOk f = true) : CSem where
  val a := upEval a γ
  good a := a.length = f.length - 1
  mul := kMul f
  zero := List.replicate (f.length - 1) 0
  val_add := fun {a b} ha hb => upEval_zipWith_add a b (ha.trans hb.symm) γ
  good_add := fun {a b} ha hb => by simp [fadd, ha, hb]
  val_smul := fun c a => upEval_smul c a γ
  good_smul := fun c {a} ha => by simp [fsmul, ha]
  val_mul := fun {a b} _ _ => upEval_kMul hf a b
  good_mul := fun {a b} _ _ => length_kMul hm a b
  val_zero := upEval_replicate_zero _ γ
  good_zero := by simp

@[simp] theorem KS_val {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true} (a : FE) :
    (KS f γ hf hm).val a = upEval a γ := rfl

theorem KS_good {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true} (a : FE) :
    (KS f γ hf hm).good a ↔ a.length = f.length - 1 := Iff.rfl

#assert_std_axioms PackLean.A12.KS PackLean.A12.length_kMul

end PackLean.A12
