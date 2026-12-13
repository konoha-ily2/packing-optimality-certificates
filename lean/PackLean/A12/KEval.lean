import PackLean.A12.Emb
import PackLean.Formal.PolySemG

/-!
# A12 F8 (part 4): `Φ_k(p*) = 0` decided in `K` (homogeneous evaluation)

Design: `plan/A12_design.md` §5 F8 (`eZeroOk`, C3) and §16.  The centre is `p* = U / W` with `U₀ U₁ U₂ W`
elements of a coefficient meaning `S` (`K`, or `L`), `W ≠ 0`.  A three-variable polynomial `p` with coefficients
in `ℚ(√ps)` and total degree `≤ d` is evaluated homogeneously:

  `homEval p = Σ emb(c_m) · U₀^{m₀} U₁^{m₁} U₂^{m₂} W^{d − |m|}`,   value `W^d · p(U / W)`  (**`homEval_val`**).

The powers are data (`pw`), checked by `powsOk` (`pw₀ = 1`, `pw_{i+1} = pw_i · a`).  **`eZero_spec`**: if
`F⁰(U/W)·W^d − S₀ G(U/W)·W^d` is the zero list, then `F⁰(p*) − S₀ G(p*) = 0`.
-/

namespace PackLean.A12.KEval

open PackLean.D28 (FE fadd fsmul Mono Poly nth)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal.FieldSem (fval Len)
open PackLean.Formal.PolySemG (pEval)
open PackLean.Formal.PolySem (monoEval monoEval_three)

/-- Total degree. -/
def mdeg (m : Mono) : Nat := nth m 0 0 + nth m 1 0 + nth m 2 0

/-- `pw₀ = one`, `pw_{i+1} = pw_i · a`, length `d + 1`. -/
def powsOk (mul : FE → FE → FE) (one a : FE) (d : Nat) (pw : List FE) : Bool :=
  pw.length == d + 1 && nth pw 0 [] == one &&
  (List.range d).all (fun i => nth pw (i + 1) [] == mul (nth pw i []) a)

/-- One monomial: `emb(c) · U₀^{m₀} U₁^{m₁} U₂^{m₂} W^{d − |m|}`. -/
def homTerm (mul : FE → FE → FE) (embc : FE → FE) (pw : List (List FE)) (d : Nat) (e : Mono × FE) : FE :=
  mul (embc e.2)
    (mul (mul (nth (nth pw 0 []) (nth e.1 0 0) []) (nth (nth pw 1 []) (nth e.1 1 0) []))
      (mul (nth (nth pw 2 []) (nth e.1 2 0) []) (nth (nth pw 3 []) (d - mdeg e.1) [])))

def homStep (mul : FE → FE → FE) (embc : FE → FE) (pw : List (List FE)) (d : Nat) (acc : FE)
    (e : Mono × FE) : FE :=
  fadd acc (homTerm mul embc pw d e)

def homEval (mul : FE → FE → FE) (embc : FE → FE) (pw : List (List FE)) (d : Nat) (zero : FE) (p : Poly) : FE :=
  p.foldl (homStep mul embc pw d) zero

/-- The degree check. -/
def degOk (d : Nat) (p : Poly) : Bool := p.all (fun e => decide (mdeg e.1 ≤ d))

noncomputable section

variable {S : CSem}

theorem powsOk_spec {one a : FE} (hone : S.good one) (hone1 : S.val one = 1) (ha : S.good a) {d : ℕ}
    {pw : List FE} (h : powsOk S.mul one a d pw = true) :
    ∀ i ≤ d, S.good (nth pw i []) ∧ S.val (nth pw i []) = S.val a ^ i := by
  simp only [powsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨_, h0⟩, hs⟩ := h
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact ⟨hone, by rw [hone1, pow_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨g, v⟩ := ih (by omega)
    rw [hs i (by omega)]
    exact ⟨S.good_mul g ha, by rw [S.val_mul g ha, v, pow_succ]⟩

/-- The value of one monomial. -/
theorem homTerm_val {embc : FE → FE} {ps : List ℕ}
    (hemb : ∀ c, Len ps c → S.good (embc c) ∧ S.val (embc c) = fval ps c)
    {pw : List (List FE)} {d : ℕ} {a : Fin 4 → ℝ}
    (hpw : ∀ k : Fin 4, ∀ i ≤ d, S.good (nth (nth pw k []) i []) ∧ S.val (nth (nth pw k []) i []) = a k ^ i)
    {e : Mono × FE} (he : e.1.length = 3 ∧ Len ps e.2) (hd : mdeg e.1 ≤ d) :
    S.good (homTerm S.mul embc pw d e) ∧
      S.val (homTerm S.mul embc pw d e) =
        fval ps e.2 * (a 0 ^ nth e.1 0 0 * a 1 ^ nth e.1 1 0 * a 2 ^ nth e.1 2 0 * a 3 ^ (d - mdeg e.1)) := by
  have hm : ∀ k : ℕ, nth e.1 k 0 ≤ mdeg e.1 ∨ 3 ≤ k := by
    intro k; unfold mdeg; rcases k with _ | _ | _ | k <;> simp <;> omega
  have P : ∀ (k : ℕ) (hk : k < 4) (i : ℕ), i ≤ d →
      S.good (nth (nth pw k []) i []) ∧ S.val (nth (nth pw k []) i []) = a ⟨k, hk⟩ ^ i :=
    fun k hk i hi => hpw ⟨k, hk⟩ i hi
  obtain ⟨g0, v0⟩ := P 0 (by norm_num) (nth e.1 0 0) (by unfold mdeg at *; omega)
  obtain ⟨g1, v1⟩ := P 1 (by norm_num) (nth e.1 1 0) (by unfold mdeg at *; omega)
  obtain ⟨g2, v2⟩ := P 2 (by norm_num) (nth e.1 2 0) (by unfold mdeg at *; omega)
  obtain ⟨g3, v3⟩ := P 3 (by norm_num) (d - mdeg e.1) (by omega)
  replace v0 : S.val (nth (nth pw 0 []) (nth e.1 0 0) []) = a 0 ^ nth e.1 0 0 := v0
  replace v1 : S.val (nth (nth pw 1 []) (nth e.1 1 0) []) = a 1 ^ nth e.1 1 0 := v1
  replace v2 : S.val (nth (nth pw 2 []) (nth e.1 2 0) []) = a 2 ^ nth e.1 2 0 := v2
  replace v3 : S.val (nth (nth pw 3 []) (d - mdeg e.1) []) = a 3 ^ (d - mdeg e.1) := v3
  obtain ⟨ge, ve⟩ := hemb e.2 he.2
  have g01 := S.good_mul g0 g1
  have g23 := S.good_mul g2 g3
  refine ⟨S.good_mul ge (S.good_mul g01 g23), ?_⟩
  unfold homTerm
  rw [S.val_mul ge (S.good_mul g01 g23), S.val_mul g01 g23, S.val_mul g0 g1, S.val_mul g2 g3, ve]
  rw [v0, v1, v2, v3]
  ring

/-- **The homogeneous value.** -/
theorem homEval_val {embc : FE → FE} {ps : List ℕ}
    (hemb : ∀ c, Len ps c → S.good (embc c) ∧ S.val (embc c) = fval ps c)
    {pw : List (List FE)} {d : ℕ} {a : Fin 4 → ℝ}
    (hpw : ∀ k : Fin 4, ∀ i ≤ d, S.good (nth (nth pw k []) i []) ∧ S.val (nth (nth pw k []) i []) = a k ^ i)
    (ha3 : a 3 ≠ 0) :
    ∀ (p : Poly), PackLean.Formal.PolySemG.WF ps p → degOk d p = true → ∀ acc : FE, S.good acc →
      S.good (p.foldl (homStep S.mul embc pw d) acc) ∧
      S.val (p.foldl (homStep S.mul embc pw d) acc) =
        S.val acc + a 3 ^ d * pEval ps p (fun k => a ⟨k.val, by omega⟩ / a 3) := by
  intro p
  induction p with
  | nil => intro _ _ acc hacc; simp [hacc, pEval]
  | cons e p ih =>
    intro hp hdeg acc hacc
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    simp only [degOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    obtain ⟨tg, tv⟩ := homTerm_val hemb hpw hp.1 hdeg.1
    have hg := S.good_add hacc tg
    obtain ⟨r1, r2⟩ := ih hp.2 hdeg.2 _ hg
    rw [List.foldl_cons, show homStep S.mul embc pw d acc e = fadd acc (homTerm S.mul embc pw d e) from rfl]
    refine ⟨r1, ?_⟩
    rw [r2]
    rw [S.val_add hacc tg, tv, PackLean.Formal.PolySemG.pEval_cons]
    obtain ⟨m0, m1, m2, hm⟩ : ∃ m0 m1 m2, e.1 = [m0, m1, m2] := by
      match e.1, hp.1.1 with
      | [m0, m1, m2], _ => exact ⟨m0, m1, m2, rfl⟩
    rw [hm, monoEval_three]
    simp only [mdeg, nth, hm, List.getD_cons_zero, List.getD_cons_succ] at tv hdeg ⊢
    have hle : m0 + m1 + m2 ≤ d := hdeg.1
    have hd : a 3 ^ d = a 3 ^ (d - (m0 + m1 + m2)) * a 3 ^ m0 * a 3 ^ m1 * a 3 ^ m2 := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    set f : Fin 3 → ℝ := fun k => a ⟨k.val, by omega⟩ / a 3 with hf
    have f0 : a ⟨((0 : Fin 3) : ℕ), by omega⟩ = a 0 := rfl
    have f1 : a ⟨((1 : Fin 3) : ℕ), by omega⟩ = a 1 := rfl
    have f2 : a ⟨((2 : Fin 3) : ℕ), by omega⟩ = a 2 := rfl
    rw [f0, f1, f2, hd, div_pow, div_pow, div_pow]
    field_simp
    ring

/-- **`Φ(p*) = 0` from the zero test in `S`.** -/
theorem eZero_spec {embc : FE → FE} {ps : List ℕ} {zK : FE → Bool}
    (hz : ∀ {x}, S.good x → zK x = true → S.val x = 0)
    (hemb : ∀ c, Len ps c → S.good (embc c) ∧ S.val (embc c) = fval ps c)
    {pw : List (List FE)} {d : ℕ} {a : Fin 4 → ℝ}
    (hpw : ∀ k : Fin 4, ∀ i ≤ d, S.good (nth (nth pw k []) i []) ∧ S.val (nth (nth pw k []) i []) = a k ^ i)
    (ha3 : a 3 ≠ 0) {F G : Poly} (hF : PackLean.Formal.PolySemG.WF ps F) (hG : PackLean.Formal.PolySemG.WF ps G)
    (hdF : degOk d F = true) (hdG : degOk d G = true) {s0 : FE} (hs0 : S.good s0)
    (h : zK (fadd (homEval S.mul embc pw d S.zero F)
      (fsmul (-1) (S.mul s0 (homEval S.mul embc pw d S.zero G)))) = true) :
    pEval ps F (fun k => a ⟨k.val, by omega⟩ / a 3) -
      S.val s0 * pEval ps G (fun k => a ⟨k.val, by omega⟩ / a 3) = 0 := by
  obtain ⟨gF, vF⟩ := homEval_val hemb hpw ha3 F hF hdF S.zero S.good_zero
  obtain ⟨gG, vG⟩ := homEval_val hemb hpw ha3 G hG hdG S.zero S.good_zero
  have g2 := S.good_smul (-1) (S.good_mul hs0 gG)
  have h0 := hz (S.good_add gF g2) h
  rw [S.val_add gF g2, S.val_smul, S.val_mul hs0 gG, vF, vG, S.val_zero] at h0
  have hd : a 3 ^ d ≠ 0 := pow_ne_zero _ ha3
  have : a 3 ^ d * (pEval ps F (fun k => a ⟨k.val, by omega⟩ / a 3) -
      S.val s0 * pEval ps G (fun k => a ⟨k.val, by omega⟩ / a 3)) = 0 := by
    push_cast at h0; linear_combination h0
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hd
  · exact h1

end

#assert_std_axioms PackLean.A12.KEval.homEval_val PackLean.A12.KEval.eZero_spec

end PackLean.A12.KEval
