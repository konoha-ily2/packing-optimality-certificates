import PackLean.A12.QExt
import PackLean.Formal.FieldSem

/-!
# A12 F6: elements of `ℚ(√p₁, …, √p_k)` inside a coefficient meaning (`emb`)

Design: `plan/A12_design.md` §5 F6 (M9).  For `S : CSem` with an element `one` of value `1` and elements
`r_p` with `r_p² − p = 0` and `r_p > 0` (checked by `embOk` with the zero test `zK` and the sign `sgnK` of
`S`), `emb` maps `a : FE` of `ℚ(√ps)` (the recursion of `FieldSem.fval`) to an element of `S` with the same
value: **`emb_val`**.  So the coordinates of the pieces and the container (`√5`, `√2`) are the same real
numbers in the far data (`Prob`, `fval`) and in `K`, `L`.
-/

namespace PackLean.A12

open PackLean.D28 (FE fadd fsmul)
open PackLean.A9q.PolySemT (CSem)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal.FieldSem (fval fval_cons fval_nil Len len_take len_drop)

/-- `Σ a_m Π_{p ∈ m} r_p` by the recursion of `fval`. -/
def emb (Smul : FE → FE → FE) (one : FE) : List ℕ → List FE → FE → FE
  | [], _, a => fsmul (a.headD 0) one
  | _ :: ps, r :: rs, a =>
    fadd (emb Smul one ps rs (a.take (a.length / 2))) (Smul r (emb Smul one ps rs (a.drop (a.length / 2))))
  | _ :: _, [], _ => []

/-- Each `r_p` has `r_p² − p = 0` and sign `+1`. -/
def embOk (Smul : FE → FE → FE) (zK : FE → Bool) (sgnK : FE → Option Int) (one : FE) :
    List ℕ → List FE → Bool
  | [], [] => true
  | p :: ps, r :: rs =>
    zK (fadd (Smul r r) (fsmul (-(p : ℤ)) one)) && sgnK r == some 1 && embOk Smul zK sgnK one ps rs
  | _, _ => false

/-- `r² = p`, `r > 0` ⇒ `r = √p` (M9). -/
theorem eq_sqrt_of_sq {r : ℝ} {p : ℕ} (h2 : r * r = p) (hr : 0 < r) : r = √(p : ℝ) := by
  rw [← h2, Real.sqrt_mul_self hr.le]

/-- **The value of `emb`.** -/
theorem emb_val {S : CSem} {zK : FE → Bool} {sgnK : FE → Option Int} {one : FE}
    (hone : S.good one) (hone1 : S.val one = 1)
    (hz : ∀ {a}, S.good a → zK a = true → S.val a = 0)
    (hK : ∀ {a s}, S.good a → sgnK a = some s → SignOk s (S.val a)) :
    ∀ (ps : List ℕ) (roots : List FE), (∀ r ∈ roots, S.good r) →
      embOk S.mul zK sgnK one ps roots = true →
      ∀ (a : FE), S.good (emb S.mul one ps roots a) ∧ S.val (emb S.mul one ps roots a) = fval ps a
  | [], [], _, _, a => by
    refine ⟨S.good_smul _ hone, ?_⟩
    simp only [emb, fval_nil]
    rw [S.val_smul, hone1, mul_one]
  | p :: ps, r :: rs, hg, h, a => by
    simp only [embOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have hr : S.good r := hg r (by simp)
    have hrs : ∀ r ∈ rs, S.good r := fun r' h' => hg r' (by simp [h'])
    obtain ⟨g1, v1⟩ := emb_val hone hone1 hz hK ps rs hrs h2 (a.take (a.length / 2))
    obtain ⟨g2, v2⟩ := emb_val hone hone1 hz hK ps rs hrs h2 (a.drop (a.length / 2))
    -- `r = √p`
    have hsq := hz (S.good_add (S.good_mul hr hr) (S.good_smul _ hone)) h0
    rw [S.val_add (S.good_mul hr hr) (S.good_smul _ hone), S.val_mul hr hr, S.val_smul, hone1] at hsq
    have hpos : 0 < S.val r := by
      rcases hK hr h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
    have hrv : S.val r = √(p : ℝ) := eq_sqrt_of_sq (by push_cast at hsq; linarith) hpos
    refine ⟨S.good_add g1 (S.good_mul hr g2), ?_⟩
    simp only [emb]
    rw [S.val_add g1 (S.good_mul hr g2), S.val_mul hr g2, v1, v2, hrv, fval_cons]
  | [], _ :: _, _, h, _ => by simp [embOk] at h
  | _ :: _, [], _, h, _ => by simp [embOk] at h

#assert_std_axioms PackLean.A12.emb_val

end PackLean.A12
