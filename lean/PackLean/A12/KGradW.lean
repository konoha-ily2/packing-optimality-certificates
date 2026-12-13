import PackLean.A12.KGrad
import PackLean.A12.UpL

/-!
# A12g: gradZero with weights in the coefficient field (`KGradW`), and `r = k √p` when `√p ∈ K`

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §15.4.4, §20.
`KGrad.lean`, `UpL.lean` and `LExt.lean` are not changed.

* `gsumTW`, `gradZeroTW`, **`gradZeroTW_spec`**: `KGrad.gsumT` with the weight of each candidate an element `ω_k`
  of the coefficient meaning (not an integer): `Σ_k val(ω_k) (∂_i F_k(p*) − S₀ ∂_i G_k(p*)) = 0`.
  With `wR j k = val(ω_k) / M` (`M > 0`) this is the hypothesis `hgz` of `NearS.nearS3_main`
  (`sum_div_zero`; the link to `hwR`, `hgz` is `NearS.kside_w` in `NearS3K.lean`).
* `linl`, `LS_val_inl`, **`RHyp_of_K`**: for `L = K[√D]` with `D ∈ K` and `√p ∈ K` (dodindod, icoinico: `p = 5`),
  the element `r` of `UpL.RHyp` is `r₅ ++ 0` with `r₅ ∈ K`, `val r₅ = k √p`; the data `rrq = r · rq`, `rT = r · T`
  are products in `L`.  `RHyp` speaks only of values, so `D` and `p` are unrelated.
  The hypothesis `hr5` (`upEval r₅ γ = k √p`) comes from two checks in `K`: the zero test of `r₅² − k² p`, and
  the sign of `r₅` equal to the sign of `k` (then `r₅ = k √p` by `sq_eq_sq'` / `abs_eq_abs`); the generator's job.
-/

namespace PackLean.A12.KGrad

open PackLean.D28 (FE fadd fsmul Mono Poly nth)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal.FieldSem (fval Len)
open PackLean.Formal.PolySemG (pEval)
open PackLean.A12.KTab (TRow headOk rowsOk tEval tEval_val)
open PackLean.A12.NearS (pder)

/-- `Σ_k ω_k (s₂ · tEval (∂_i F_k) − S₀' · tEval (∂_i G_k))`, the weights `ω_k` elements of the field. -/
def gsumTW (mul : FE → FE → FE) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int) (s0 : FE) (i : Nat) :
    List (FE × Poly × Poly) → Option FE
  | [] => some zero
  | x :: rest =>
    match tEval zero tab k d (pder i x.2.1), tEval zero tab k d (pder i x.2.2),
      gsumTW mul zero tab k d s2 s0 i rest with
    | some f, some g, some z => some (fadd z (mul x.1 (fadd (fsmul s2 f) (fsmul (-1) (mul s0 g)))))
    | _, _, _ => none

def gradZeroTW (mul : FE → FE → FE) (zK : FE → Bool) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int)
    (s0 : FE) (i : Nat) (fs : List (FE × Poly × Poly)) : Bool :=
  match gsumTW mul zero tab k d s2 s0 i fs with
  | some z => zK z
  | none => false

noncomputable section

variable {S : CSem}

theorem gsumTW_val {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {s2 : ℤ} {s0 : FE} (hs0 : S.good s0) {S0 : ℝ} (hS0 : S.val s0 = s2 * S0) (i : ℕ) :
    ∀ (fs : List (FE × Poly × Poly)), (∀ x ∈ fs, S.good x.1 ∧ PackLean.Formal.PolySemG.WF [p] x.2.1 ∧
        PackLean.Formal.PolySemG.WF [p] x.2.2) → ∀ {z : FE}, gsumTW S.mul S.zero tab k d s2 s0 i fs = some z →
      S.good z ∧ S.val z = s2 * k * a 3 ^ d * (fs.map (fun x => S.val x.1 *
        (pEval [p] (pder i x.2.1) (fun j => a j.val / a 3) - S0 * pEval [p] (pder i x.2.2) (fun j => a j.val / a 3)))).sum := by
  intro fs
  induction fs with
  | nil => intro _ z hz; simp only [gsumTW, Option.some.injEq] at hz; subst hz; simp [S.good_zero, S.val_zero]
  | cons x fs ih =>
    intro hw z hz
    have hx := hw x (by simp)
    have hw' : ∀ y ∈ fs, _ := fun y hy => hw y (by simp [hy])
    simp only [gsumTW] at hz
    split at hz
    · rename_i f g z' h0 h1 h2
      simp only [Option.some.injEq] at hz
      subst hz
      obtain ⟨gf, vf⟩ := tEval_val hone hone1 hg hlen hh hr ha4 ha3 _ (pder_WF i hx.2.1) h0
      obtain ⟨gG, vG⟩ := tEval_val hone hone1 hg hlen hh hr ha4 ha3 _ (pder_WF i hx.2.2) h1
      obtain ⟨gz, vz⟩ := ih hw' h2
      have g1 := S.good_smul s2 gf
      have g2 := S.good_smul (-1) (S.good_mul hs0 gG)
      have g3 := S.good_mul hx.1 (S.good_add g1 g2)
      refine ⟨S.good_add gz g3, ?_⟩
      rw [S.val_add gz g3, S.val_mul hx.1 (S.good_add g1 g2), S.val_add g1 g2, S.val_smul, S.val_smul,
        S.val_mul hs0 gG, vf, vG, vz, hS0, List.map_cons, List.sum_cons]
      push_cast
      ring
    · simp at hz

/-- **gradZero with weights in the field**: `Σ_k val(ω_k) (∂_i F_k(p*) − S₀ ∂_i G_k(p*)) = 0`. -/
theorem gradZeroTW_spec {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} (hk : k ≠ 0) {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {zK : FE → Bool} (hz : ∀ {x}, S.good x → zK x = true → S.val x = 0)
    {s2 : ℤ} (hs2 : s2 ≠ 0) {s0 : FE} (hs0 : S.good s0) {S0 : ℝ} (hS0 : S.val s0 = s2 * S0) (i : ℕ)
    {fs : List (FE × Poly × Poly)}
    (hw : ∀ x ∈ fs, S.good x.1 ∧ PackLean.Formal.PolySemG.WF [p] x.2.1 ∧ PackLean.Formal.PolySemG.WF [p] x.2.2)
    (h : gradZeroTW S.mul zK S.zero tab k d s2 s0 i fs = true) :
    (fs.map (fun x => S.val x.1 * (pEval [p] (pder i x.2.1) (fun j => a j.val / a 3) -
      S0 * pEval [p] (pder i x.2.2) (fun j => a j.val / a 3)))).sum = 0 := by
  unfold gradZeroTW at h
  split at h
  · rename_i z hz'
    obtain ⟨gz, vz⟩ := gsumTW_val hone hone1 hg hlen hh hr ha4 ha3 hs0 hS0 i fs hw hz'
    have h0 := hz gz h
    rw [vz] at h0
    have hne : (s2 : ℝ) * k * a 3 ^ d ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hs2) (by exact_mod_cast hk)) (pow_ne_zero _ ha3)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hne
    · exact h1
  · simp at h

/-- Dividing the weights by a common scale `M` keeps the sum zero (`wR = val ω / M`). -/
theorem sum_div_zero {ι : Type*} (l : List ι) (w f : ι → ℝ) (M : ℝ) (h : (l.map (fun x => w x * f x)).sum = 0) :
    (l.map (fun x => w x / M * f x)).sum = 0 := by
  have e : ∀ l : List ι, (l.map (fun x => w x / M * f x)).sum = (l.map (fun x => w x * f x)).sum / M := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [e, h, zero_div]

end

#assert_std_axioms PackLean.A12.KGrad.gsumTW_val PackLean.A12.KGrad.gradZeroTW_spec PackLean.A12.KGrad.sum_div_zero

end PackLean.A12.KGrad

namespace PackLean.A12.UpL

open PackLean.D28 (FE nth)

/-- An element `u` of `K` seen in `L = K[√D]`: `u ++ 0`. -/
def linl (f : UP) (u : FE) : FE := u ++ List.replicate (f.length - 1) 0

section
variable {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true} {D : FE}
  {hDl : D.length = f.length - 1} {hD : 0 ≤ upEval D γ}

theorem LS_val_inl {u : FE} (hu : u.length = f.length - 1) :
    (LS f γ hf hm D hDl hD).val (linl f u) = upEval u γ := by
  rw [linl, LS_val_append hu, upEval_replicate_zero]; ring

theorem LS_good_inl {u : FE} (hu : u.length = f.length - 1) : (LS f γ hf hm D hDl hD).good (linl f u) := by
  apply LS_good_of_len
  simp only [linl, List.length_append, List.length_replicate, hu]; omega

/-- **`RHyp` for `L = K[√D]` when `√p ∈ K`**: `r = r₅ ++ 0` with `r₅ ∈ K`, `val r₅ = k √p`, and the data
`rrq`, `rT` the products `r · rq`, `r · T` in `L`. -/
theorem RHyp_of_K {p : ℕ} {k : ℤ} {r5 : FE} (hr5l : r5.length = f.length - 1) (hr5 : upEval r5 γ = k * √(p : ℝ))
    {rq rrq T rT : List FE}
    (grq : ∀ e < 9, (LS f γ hf hm D hDl hD).good (nth rq e []))
    (gT : ∀ i < 3, (LS f γ hf hm D hDl hD).good (nth T i []))
    (hrrq : ∀ e < 9, nth rrq e [] = lmul f D (linl f r5) (nth rq e []))
    (hrT : ∀ i < 3, nth rT i [] = lmul f D (linl f r5) (nth T i [])) :
    RHyp (LS f γ hf hm D hDl hD) p k rq rrq T rT := by
  have gr : (LS f γ hf hm D hDl hD).good (linl f r5) := LS_good_inl hr5l
  have vr : (LS f γ hf hm D hDl hD).val (linl f r5) = k * √(p : ℝ) := by rw [LS_val_inl hr5l, hr5]
  refine ⟨grq, ?_, ?_, gT, ?_, ?_⟩
  · intro e he
    rw [hrrq e he]
    exact (LS f γ hf hm D hDl hD).good_mul gr (grq e he)
  · intro e he
    rw [hrrq e he]
    exact ((LS f γ hf hm D hDl hD).val_mul gr (grq e he)).trans (by rw [vr])
  · intro i hi
    rw [hrT i hi]
    exact (LS f γ hf hm D hDl hD).good_mul gr (gT i hi)
  · intro i hi
    rw [hrT i hi]
    exact ((LS f γ hf hm D hDl hD).val_mul gr (gT i hi)).trans (by rw [vr])

end

#assert_std_axioms PackLean.A12.UpL.RHyp_of_K

end PackLean.A12.UpL
