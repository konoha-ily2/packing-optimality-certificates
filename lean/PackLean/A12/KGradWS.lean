import PackLean.A12.NearS3K

/-!
# A14 stage 3: `gradZeroTW` of one W group from its terms, one candidate at a time (`KGradWS`)

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §23.5.
`KGradW.lean` and `NearS3K.lean` are not changed.

`gradZeroTW` on the list `wFs P cands om W` is one kernel computation: for every candidate of the group two
table evaluations and two products in the field.  For icoinico (degree 48, entries of 9,000 digits) that one
computation went past the memory limit of a runner (14 GB, six of six, 12/08).  Here the same check in pieces:

* `gtermTW`: the term of one candidate, `ω · (s₂ · tEval (∂_i F) − S₀' · tEval (∂_i G))`.
* `gtermW … W m e`: the term of the `m`-th entry of the group `W` is the element `e` (a Bool; `e` is data).
* `esum`: the sum of the terms in the order of `gsumTW` (`esum (e :: es) = esum es + e`).
* **`gsumTW_wFs`**: if the term of every entry is the given element, `gsumTW = some (esum es)`.
* **`gradZeroTW_of_terms`**, `gradZeroTW_of_terms3` (a group of three): with the zero test of `esum es`,
  `gradZeroTW … (wFs P cands om W) = true`, the hypothesis `gz_all` of `KSide.kside_gen` word for word.

Nothing is assumed about the elements `e`: a wrong `e` makes `gtermW` false.
-/

namespace PackLean.A12.KGrad

open PackLean.D28 (FE fadd fsmul Poly nth)
open PackLean.D16 (Prob Cand)
open PackLean.A12.KTab (TRow tEval)
open PackLean.A12.NearS (pder wFs)
open PackLean.A12.NearX (F0P GP cd0)

/-- The term of one candidate in `gsumTW`. -/
def gtermTW (mul : FE → FE → FE) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int) (s0 : FE) (i : Nat)
    (x : FE × Poly × Poly) : Option FE :=
  match tEval zero tab k d (pder i x.2.1), tEval zero tab k d (pder i x.2.2) with
  | some f, some g => some (mul x.1 (fadd (fsmul s2 f) (fsmul (-1) (mul s0 g))))
  | _, _ => none

/-- The term of the `m`-th entry of the W group `W` is `e`. -/
def gtermW (mul : FE → FE → FE) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int) (s0 : FE) (i : Nat)
    (P : Prob) (cands : List Cand) (om : ℕ → FE) (W : List (ℕ × ℕ)) (m : Nat) (e : FE) : Bool :=
  match gtermTW mul zero tab k d s2 s0 i
      (om (nth W m (0, 0)).1, F0P P (nth cands (nth W m (0, 0)).1 cd0), GP P (nth cands (nth W m (0, 0)).1 cd0)) with
  | some t => t == e
  | none => false

/-- The sum of the terms, in the order of `gsumTW`. -/
def esum (zero : FE) : List FE → FE
  | [] => zero
  | e :: es => fadd (esum zero es) e

theorem gtermW_succ (mul : FE → FE → FE) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int) (s0 : FE)
    (i : Nat) (P : Prob) (cands : List Cand) (om : ℕ → FE) (x : ℕ × ℕ) (W : List (ℕ × ℕ)) (m : Nat) (e : FE) :
    gtermW mul zero tab k d s2 s0 i P cands om (x :: W) (m + 1) e = gtermW mul zero tab k d s2 s0 i P cands om W m e := by
  have hn : nth (x :: W) (m + 1) (0, 0) = nth W m (0, 0) := rfl
  unfold gtermW
  rw [hn]

theorem gtermW_zero {mul : FE → FE → FE} {zero : FE} {tab : List TRow} {k : Int} {d : Nat} {s2 : Int} {s0 : FE}
    {i : Nat} {P : Prob} {cands : List Cand} {om : ℕ → FE} {x : ℕ × ℕ} {W : List (ℕ × ℕ)} {e : FE}
    (h : gtermW mul zero tab k d s2 s0 i P cands om (x :: W) 0 e = true) :
    gtermTW mul zero tab k d s2 s0 i (om x.1, F0P P (nth cands x.1 cd0), GP P (nth cands x.1 cd0)) = some e := by
  have hn : nth (x :: W) 0 (0, 0) = x := rfl
  unfold gtermW at h
  rw [hn] at h
  split at h
  · rename_i t ht
    rw [ht, beq_iff_eq.1 h]
  · exact absurd h (by simp)

theorem gsumTW_wFs {mul : FE → FE → FE} {zero : FE} {tab : List TRow} {k : Int} {d : Nat} {s2 : Int} {s0 : FE}
    {i : Nat} {P : Prob} {cands : List Cand} {om : ℕ → FE} :
    ∀ (W : List (ℕ × ℕ)) (es : List FE), es.length = W.length →
      (∀ m < W.length, gtermW mul zero tab k d s2 s0 i P cands om W m (nth es m []) = true) →
      gsumTW mul zero tab k d s2 s0 i (wFs P cands om W) = some (esum zero es) := by
  intro W
  induction W with
  | nil =>
    intro es hl _
    cases es with
    | nil => rfl
    | cons e es => simp at hl
  | cons x W ih =>
    intro es hl h
    cases es with
    | nil => simp at hl
    | cons e es =>
      have h0 := gtermW_zero (h 0 (Nat.succ_pos _))
      have ih' := ih es (Nat.succ.inj hl) (fun m hm => by
        have h1 := h (m + 1) (Nat.succ_lt_succ hm)
        rwa [gtermW_succ] at h1)
      have hn : nth (e :: es) 0 [] = e := rfl
      rw [hn] at h0
      unfold gtermTW at h0
      split at h0
      · rename_i f g hf hg
        simp only [Option.some.injEq] at h0
        subst h0
        simp only [wFs, List.map_cons, gsumTW] at ih' ⊢
        rw [hf, hg, ih']
        rfl
      · exact absurd h0 (by simp)

/-- **`gradZeroTW` from the terms**: every term is the given element and their sum passes the zero test. -/
theorem gradZeroTW_of_terms {mul : FE → FE → FE} {zK : FE → Bool} {zero : FE} {tab : List TRow} {k : Int} {d : Nat}
    {s2 : Int} {s0 : FE} {i : Nat} {P : Prob} {cands : List Cand} {om : ℕ → FE} {W : List (ℕ × ℕ)} (es : List FE)
    (hl : es.length = W.length)
    (h : ∀ m < W.length, gtermW mul zero tab k d s2 s0 i P cands om W m (nth es m []) = true)
    (hz : zK (esum zero es) = true) :
    gradZeroTW mul zK zero tab k d s2 s0 i (wFs P cands om W) = true := by
  unfold gradZeroTW
  rw [gsumTW_wFs W es hl h]
  exact hz

/-- The same for a group of three candidates, the terms given one by one. -/
theorem gradZeroTW_of_terms3 {mul : FE → FE → FE} {zK : FE → Bool} {zero : FE} {tab : List TRow} {k : Int} {d : Nat}
    {s2 : Int} {s0 : FE} {i : Nat} {P : Prob} {cands : List Cand} {om : ℕ → FE} {W : List (ℕ × ℕ)} {e0 e1 e2 : FE}
    (hW : W.length = 3)
    (h0 : gtermW mul zero tab k d s2 s0 i P cands om W 0 e0 = true)
    (h1 : gtermW mul zero tab k d s2 s0 i P cands om W 1 e1 = true)
    (h2 : gtermW mul zero tab k d s2 s0 i P cands om W 2 e2 = true)
    (hz : zK (esum zero [e0, e1, e2]) = true) :
    gradZeroTW mul zK zero tab k d s2 s0 i (wFs P cands om W) = true := by
  refine gradZeroTW_of_terms [e0, e1, e2] (by simp [hW]) (fun m hm => ?_) hz
  rw [hW] at hm
  interval_cases m
  · exact h0
  · exact h1
  · exact h2

#assert_std_axioms PackLean.A12.KGrad.gsumTW_wFs PackLean.A12.KGrad.gradZeroTW_of_terms
  PackLean.A12.KGrad.gradZeroTW_of_terms3

end PackLean.A12.KGrad
