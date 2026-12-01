import PackLean.A9q.PolySemT
import PackLean.A9q.LocalXCore
import PackLean.A9q.Tower

/-!
# A9q stage 4: the tower integers as coefficients (`TS : CSem`)

Design: `plan/A9q_dodintet_eq_design.md` §10.  A coefficient `a : FE` of length 8 is the tower integer `toT a`
(`A9q.LocalX`), with value `tv a = (toT a).toR`.

* `TS : PolySemT.CSem`: `tv` is additive on lists of length 8, `ℤ`-homogeneous, multiplicative for `tm`;
  so all of `PolySemT` (sums, products, the box test `shiftLbN_spec`) holds for the polynomials of `LocalXCore`.
* `tv_dot`: `tv a = Σ aᵢ βᵢ` with the basis `bas = [1, φ, √c₁, φ√c₁, √c₃, φ√c₃, √c₁√c₃, φ√c₁√c₃]`.
* **`brk_of_sqbOk`**: `sqbOkX P = true` gives `TS.Brk P.sqb (2 ^ P.sqk)` (`loHi` brackets `2^sqk · tv`).
* `tsg_spec`: `tsg a ≥ 0 → 0 ≤ tv a` (the sign of `T`).
-/

namespace PackLean.A9q.TowerSem

open PackLean.D28 (FE fadd fsmul fneg loHi nth)
open PackLean.A9q.Tower
open PackLean.A9q.LocalX (toT ofT tm tsg tz tI tE PrmX sqbOkX)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal.PolySemG (loStep loHi_eq loStep_bd)

/-- The value of a tower coefficient. -/
noncomputable def tv (a : FE) : ℝ := (toT a).toR

/-- Good coefficients: length 8. -/
def G8 (a : FE) : Prop := a.length = 8

theorem eq8 {a : FE} (h : G8 a) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 : ℤ, a = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  unfold G8 at h
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- The basis values, index `4k + 2j + i` for `φ^i √c₁^j √c₃^k`. -/
noncomputable def bas : List ℝ :=
  [1, phi, √C1.toR, phi * √C1.toR, √C3.toR, phi * √C3.toR, √C1.toR * √C3.toR, phi * √C1.toR * √C3.toR]

theorem tv_expand (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) :
    tv [a0, a1, a2, a3, a4, a5, a6, a7] =
      a0 + a1 * phi + a2 * √C1.toR + a3 * (phi * √C1.toR) + a4 * √C3.toR + a5 * (phi * √C3.toR)
        + a6 * (√C1.toR * √C3.toR) + a7 * (phi * √C1.toR * √C3.toR) := by
  simp only [tv, toT, nth, T.toR, L1.toR, Zp.toR, List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem getD_map_mul (c : ℤ) : ∀ (a : List ℤ) (i : ℕ), (a.map (fun x => c * x)).getD i 0 = c * a.getD i 0
  | [], i => by simp
  | x :: a, 0 => by simp
  | x :: a, i + 1 => by simp only [List.map_cons, List.getD_cons_succ]; exact getD_map_mul c a i

theorem tv_smul (c : ℤ) (a : FE) : tv (fsmul c a) = c * tv a := by
  simp only [tv, toT, nth, fsmul, getD_map_mul, T.toR, L1.toR, Zp.toR]
  push_cast
  ring

theorem toT_ofT (x : T) : toT (ofT x) = x := by
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, h⟩⟩⟩ := x
  rfl

theorem tv_tm (a b : FE) : tv (tm a b) = tv a * tv b := by
  simp only [tv, tm, toT_ofT, T.toR_mul]

theorem tv_add {a b : FE} (ha : G8 a) (hb : G8 b) : tv (fadd a b) = tv a + tv b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eq8 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := eq8 hb
  simp only [fadd, List.zipWith_cons_cons, List.zipWith_nil_left, tv_expand]
  push_cast
  ring

theorem g8_add {a b : FE} (ha : G8 a) (hb : G8 b) : G8 (fadd a b) := by
  unfold G8 at *; simp [fadd, ha, hb]

theorem g8_smul (c : ℤ) {a : FE} (ha : G8 a) : G8 (fsmul c a) := by
  unfold G8 at *; simp [fsmul, ha]

theorem g8_tm (a b : FE) : G8 (tm a b) := rfl

theorem tv_tz : tv tz = 0 := by
  simp only [tz, tv_expand]; push_cast; ring

/-- The tower coefficients as a `CSem`. -/
noncomputable def TS : CSem where
  val := tv
  good := G8
  mul := tm
  zero := tz
  val_add := tv_add
  good_add := g8_add
  val_smul := tv_smul
  good_smul := g8_smul
  val_mul := fun _ _ => tv_tm _ _
  good_mul := fun _ _ => g8_tm _ _
  val_zero := tv_tz
  good_zero := rfl

/-! ## The bracket -/

/-- `Σ aᵢ βᵢ` -/
noncomputable def dotR : List ℤ → List ℝ → ℝ
  | a :: c, b :: β => (a : ℝ) * b + dotR c β
  | _, _ => 0

theorem tv_dot {a : FE} (ha : G8 a) : tv a = dotR a bas := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eq8 ha
  simp only [tv_expand, dotR, bas]
  ring

theorem loFoldB (K : ℝ) : ∀ (c : List ℤ) (sqb : List (ℤ × ℤ)) (β : List ℝ), c.length = β.length →
    sqb.length = β.length →
    (∀ i, i < β.length → ((sqb.getD i (0, 0)).1 : ℝ) ≤ K * β.getD i 0 ∧ K * β.getD i 0 ≤ (sqb.getD i (0, 0)).2) →
    ∀ (acc : ℤ × ℤ) (X : ℝ), (acc.1 : ℝ) ≤ X → X ≤ acc.2 →
    (((List.zip c sqb).foldl loStep acc).1 : ℝ) ≤ X + K * dotR c β ∧
      X + K * dotR c β ≤ ((List.zip c sqb).foldl loStep acc).2
  | [], sqb, β, _, _, _, acc, X, h1, h2 => by cases β <;> simp [dotR, h1, h2]
  | cm :: c, [], β, hc, hs, _, _, _, _, _ => by simp at hc hs; omega
  | cm :: c, _ :: sqb, [], hc, _, _, _, _, _, _ => by simp at hc
  | cm :: c, (a, b) :: sqb, v :: β, hc, hs, hb, acc, X, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hc hs
    have h0 := hb 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have hav : (a : ℝ) ≤ K * v := h0.1
    have hvb : K * v ≤ b := h0.2
    obtain ⟨g1, g2⟩ := loStep_bd acc X (K * v) cm a b h1 h2 hav hvb
    have ht : ∀ i, i < β.length → ((sqb.getD i (0, 0)).1 : ℝ) ≤ K * β.getD i 0 ∧
        K * β.getD i 0 ≤ (sqb.getD i (0, 0)).2 := fun i hi => by
      have := hb (i + 1) (by simp; omega)
      simpa only [List.getD_cons_succ] using this
    have ih := loFoldB K c sqb β hc hs ht _ _ g1 g2
    simp only [List.zip_cons_cons, List.foldl_cons]
    have hd : dotR (cm :: c) (v :: β) = cm * v + dotR c β := rfl
    rw [hd]
    constructor
    · have := ih.1; linarith
    · have := ih.2; linarith

/-- If the 8 basis values are bracketed, `loHi` brackets `K · tv`. -/
theorem brk_of {sqb : List (ℤ × ℤ)} {K : ℝ} (hl : sqb.length = 8)
    (hb : ∀ i, i < 8 → ((sqb.getD i (0, 0)).1 : ℝ) ≤ K * bas.getD i 0 ∧ K * bas.getD i 0 ≤ (sqb.getD i (0, 0)).2) :
    TS.Brk sqb K := by
  intro c hc
  change G8 c at hc
  change ((loHi sqb c).1 : ℝ) ≤ K * tv c ∧ K * tv c ≤ (loHi sqb c).2
  have h := loFoldB K c sqb bas (by rw [hc]; rfl) (by rw [hl]; rfl) (fun i hi => hb i (by simpa [bas] using hi))
    (0, 0) 0 (by simp) (by simp)
  rw [loHi_eq, tv_dot hc]
  simpa using h

theorem tv_fneg (a : FE) : tv (fneg a) = -tv a := by
  have : fneg a = fsmul (-1) a := by simp [fneg, fsmul]
  rw [this, tv_smul]; push_cast; ring

theorem tv_tI (c : ℤ) : tv (tI c) = c := by simp only [tI, tv_expand]; push_cast; ring

theorem g8_tE (i : ℕ) : G8 (tE i) := by simp [G8, tE]

theorem g8_tI (c : ℤ) : G8 (tI c) := rfl

theorem g8_fneg {a : FE} (ha : G8 a) : G8 (fneg a) := by unfold G8 at *; simp [fneg, ha]

theorem tv_tE (i : ℕ) (hi : i < 8) : tv (tE i) = bas.getD i 0 := by
  interval_cases i <;> simp [tE, List.range, List.range.loop, tv_expand, bas]

/-- The sign of a tower coefficient. -/
theorem tsg_nonneg {a : FE} (h : tsg a ≥ 0) : 0 ≤ tv a := by
  unfold tsg at h
  exact T.nonneg_of_sgn (by omega)

/-- **The bracket of the basis from `sqbOkX`.** -/
theorem brk_of_sqbOk {P : PrmX} (h : sqbOkX P = true) : TS.Brk P.sqb ((2 : ℝ) ^ P.sqk) := by
  simp only [sqbOkX, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hl, hall⟩ := h
  refine brk_of hl (fun i hi => ?_)
  obtain ⟨h1, h2⟩ := hall i hi
  have e1 := tsg_nonneg h1
  have e2 := tsg_nonneg h2
  rw [tv_add (g8_smul _ (g8_tE i)) (g8_fneg (g8_tI _)), tv_smul, tv_fneg, tv_tI, tv_tE i hi] at e1
  rw [tv_add (g8_tI _) (g8_fneg (g8_smul _ (g8_tE i))), tv_fneg, tv_smul, tv_tI, tv_tE i hi] at e2
  simp only [nth] at e1 e2
  push_cast at e1 e2
  constructor <;> linarith

#assert_std_axioms PackLean.A9q.TowerSem.brk_of_sqbOk PackLean.A9q.TowerSem.TS

end PackLean.A9q.TowerSem
