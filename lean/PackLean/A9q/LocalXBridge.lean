import PackLean.A9q.LocalXRun

/-!
# A9q stage 4: the rational tubes of way Y inside the wide K tubes (the bridge to `HLocX`)

Design: `plan/A9q_dodintet_eq_design.md` §10.5.1.  The far L leaves (`HLocX` of `A9q/FarX.lean`) are decided with
the rational tubes of way Y (`PX.tA`, `PX.tB`, base and direction rational, centre in ℚ(√5)); the local lemma is
shown on the K tubes of `LocalXData` widened by `2^−20`.  The Bool `bridgeOkX` (`A9q/LocalXChk.lean`) gives:

* **`cube_bridge`**: a rotation of `q_Y ⊗ (1, p)`, `|pᵢ| ≤ r₀`, is a rotation of `q_K ⊗ (1, p')`, `|p'ᵢ| ≤ r₀'`
  (`p' = w / w₀`, `w = q̄_K ⊗ q_Y ⊗ (1, p)` is linear in `p`, checked at the 8 corners);
* **`inside_bridge`**: a point of the parallelogram of way Y is a point of the wide K parallelogram (the K
  coordinates are affine in the coordinates of way Y, checked at the 4 corners).
-/

namespace PackLean.A9q.LocalXBridge

open PackLean.D28 (FE nth fadd fsmul fneg)
open PackLean.D45DT (Tube Prm Rat2 PS fz)
open PackLean.A9q.LocalX
open PackLean.A9q.TowerSem (tv G8 tv_add g8_add tv_smul g8_smul tv_tI g8_tI tv_tm g8_tm tv_fneg g8_fneg tv_expand
  tsg_nonneg)
open PackLean.A9q.LocalXVal (qa qcX tXx tYx tubeG)
open PackLean.Formal.FieldSem (fval)
open PackLean.Formal.DTLocalBox (ratR ratR_neg aff2 QRotT)
open PackLean.Formal.TetintLocalForm (qmulR)

noncomputable section

/-! ## 1. Tower values -/

theorem tsg_pos {a : FE} (h : tsg a = 1) : 0 < tv a := by
  have := PackLean.A9q.Tower.T.sgn_spec (toT a)
  unfold PackLean.A9q.Tower.SignOk at this
  unfold tsg at h
  rcases this with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · exact h1
  · omega
  · omega

theorem g8_fsub8 {a b : FE} (ha : G8 a) (hb : G8 b) : G8 (fsub8 a b) := g8_add ha (g8_fneg hb)
theorem tv_fsub8 {a b : FE} (ha : G8 a) (hb : G8 b) : tv (fsub8 a b) = tv a - tv b := by
  rw [fsub8, tv_add ha (g8_fneg hb), tv_fneg]; ring

theorem g8_emb (a : FE) : G8 (emb a) := rfl

theorem tv_emb {a : FE} (h : a.length = 2) : tv (emb a) = fval PS a := by
  match a, h with
  | [a0, a1], _ =>
    simp only [emb, List.getD_cons_zero, List.getD_cons_succ, tv_expand, PS, fval, List.length_cons,
      List.length_nil, List.take, List.drop, List.headD]
    simp only [PackLean.A9q.Tower.phi]
    push_cast
    norm_num
    ring

/-- the real quaternion of a list of tower integers -/
def qv (a : List FE) : ℝ × ℝ × ℝ × ℝ := (tv (nth a 0 tz), tv (nth a 1 tz), tv (nth a 2 tz), tv (nth a 3 tz))

theorem qmT_val (a b : List FE) :
    qv (qmT a b) = qmulR (qv a).1 (qv a).2.1 (qv a).2.2.1 (qv a).2.2.2 (qv b).1 (qv b).2.1 (qv b).2.2.1 (qv b).2.2.2 := by
  have g := fun x y => g8_tm x y
  simp only [qv, qmT, nth, List.getD_cons_zero, List.getD_cons_succ, qmulR]
  simp only [tv_fsub8 (g8_fsub8 (g8_fsub8 (g _ _) (g _ _)) (g _ _)) (g _ _), tv_fsub8 (g8_fsub8 (g _ _) (g _ _)) (g _ _),
    tv_fsub8 (g _ _) (g _ _), tv_fsub8 (g8_add (g8_add (g _ _) (g _ _)) (g _ _)) (g _ _),
    tv_add (g8_add (g _ _) (g _ _)) (g _ _), tv_add (g _ _) (g _ _),
    tv_add (g8_fsub8 (g _ _) (g _ _)) (g _ _), tv_add (g8_add (g8_fsub8 (g _ _) (g _ _)) (g _ _)) (g _ _),
    tv_fsub8 (g8_add (g _ _) (g _ _)) (g _ _), tv_add (g8_fsub8 (g8_add (g _ _) (g _ _)) (g _ _)) (g _ _), tv_tm]

/-! ## 2. Quaternions -/

theorem qmul_assoc (a b c : ℝ × ℝ × ℝ × ℝ) :
    qmulR (qmulR a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2).1
      (qmulR a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2).2.1
      (qmulR a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2).2.2.1
      (qmulR a.1 a.2.1 a.2.2.1 a.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2).2.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2
    = qmulR a.1 a.2.1 a.2.2.1 a.2.2.2 (qmulR b.1 b.2.1 b.2.2.1 b.2.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2).1
      (qmulR b.1 b.2.1 b.2.2.1 b.2.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2).2.1
      (qmulR b.1 b.2.1 b.2.2.1 b.2.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2).2.2.1
      (qmulR b.1 b.2.1 b.2.2.1 b.2.2.2 c.1 c.2.1 c.2.2.1 c.2.2.2).2.2.2 := by
  simp only [qmulR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `q ⊗ (q̄ ⊗ x) = |q|²·x` -/
theorem qmul_conj (a b c d : ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    qmulR a b c d (qmulR a (-b) (-c) (-d) x.1 x.2.1 x.2.2.1 x.2.2.2).1
      (qmulR a (-b) (-c) (-d) x.1 x.2.1 x.2.2.1 x.2.2.2).2.1
      (qmulR a (-b) (-c) (-d) x.1 x.2.1 x.2.2.1 x.2.2.2).2.2.1
      (qmulR a (-b) (-c) (-d) x.1 x.2.1 x.2.2.1 x.2.2.2).2.2.2
    = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * x.1, (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * x.2.1,
       (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * x.2.2.1, (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * x.2.2.2) := by
  simp only [qmulR, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `QRotT` does not see a positive factor. -/
theorem qrot_smul {R : PackLean.Formal.PolyLP.M3} {q : ℝ × ℝ × ℝ × ℝ} (h : QRotT R q) {l : ℝ} (hl : 0 < l) :
    QRotT R (l * q.1, l * q.2.1, l * q.2.2.1, l * q.2.2.2) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun k hk => ?_⟩
  · have : (l * q.1) ^ 2 + (l * q.2.1) ^ 2 + (l * q.2.2.1) ^ 2 + (l * q.2.2.2) ^ 2
        = l ^ 2 * (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2) := by ring
    rw [this]; positivity
  · have e := h2 k hk
    have hs : ∀ j < 9, nth (PackLean.Formal.QuadSem.rqList (l * q.1) (l * q.2.1) (l * q.2.2.1) (l * q.2.2.2)) j 0
        = l ^ 2 * nth (PackLean.Formal.QuadSem.rqList q.1 q.2.1 q.2.2.1 q.2.2.2) j 0 := by
      intro j hj
      interval_cases j <;> simp [PackLean.Formal.QuadSem.rqList, nth] <;> ring
    rw [hs k hk, e]; ring

/-! ## 3. Affine functions on a cube -/

/-- An affine function that is `≥ 0` at the eight corners of `[−r, r]³` is `≥ 0` on the cube; the same with `>`. -/
theorem aff3 (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ x y z, F x y z = F 0 0 0 + (F 1 0 0 - F 0 0 0) * x + (F 0 1 0 - F 0 0 0) * y + (F 0 0 1 - F 0 0 0) * z)
    {r x y z : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) :
    ∃ a b c : ℝ, (a = r ∨ a = -r) ∧ (b = r ∨ b = -r) ∧ (c = r ∨ c = -r) ∧ F a b c ≤ F x y z := by
  set α := F 1 0 0 - F 0 0 0
  set β := F 0 1 0 - F 0 0 0
  set γ := F 0 0 1 - F 0 0 0
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  obtain ⟨a, ha, hxa⟩ : ∃ a, (a = r ∨ a = -r) ∧ α * a ≤ α * x := by
    rcases le_total 0 α with h | h
    · exact ⟨-r, Or.inr rfl, mul_le_mul_of_nonneg_left hx1 h⟩
    · exact ⟨r, Or.inl rfl, mul_le_mul_of_nonpos_left hx2 h⟩
  obtain ⟨b, hb, hyb⟩ : ∃ b, (b = r ∨ b = -r) ∧ β * b ≤ β * y := by
    rcases le_total 0 β with h | h
    · exact ⟨-r, Or.inr rfl, mul_le_mul_of_nonneg_left hy1 h⟩
    · exact ⟨r, Or.inl rfl, mul_le_mul_of_nonpos_left hy2 h⟩
  obtain ⟨c, hc, hzc⟩ : ∃ c, (c = r ∨ c = -r) ∧ γ * c ≤ γ * z := by
    rcases le_total 0 γ with h | h
    · exact ⟨-r, Or.inr rfl, mul_le_mul_of_nonneg_left hz1 h⟩
    · exact ⟨r, Or.inl rfl, mul_le_mul_of_nonpos_left hz2 h⟩
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  rw [hF a b c, hF x y z]
  linarith

/-! ## 4. The cube -/

theorem nth_range4 (f : ℕ → FE) {i : ℕ} (hi : i < 4) : nth ((List.range 4).map f) i tz = f i := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem qY_val {tY : Tube} (hq4 : tY.q.length = 4) (hq2 : tY.q.all (·.length == 2) = true) {i : ℕ} (hi : i < 4) :
    tv (nth ((List.range 4).map (fun i => emb (nth tY.q i []))) i tz) = PackLean.Formal.DTLocalBox.qa tY i := by
  rw [nth_range4 _ hi, PackLean.Formal.DTLocalBox.qa]
  have hl : (nth tY.q i []).length = 2 := by
    have hm : nth tY.q i [] ∈ tY.q := by
      unfold nth; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := List.all_eq_true.1 hq2 _ hm
    simpa using this
  have e : nth tY.q i fz = nth tY.q i [] := by
    unfold nth; rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [e, tv_emb hl]

/-- the values of the corner quaternions are good -/
theorem g8_qmT (a b : List FE) : ∀ i, i < 4 → G8 (nth (qmT a b) i tz) := by
  intro i hi
  simp only [qmT]
  interval_cases i <;> simp only [nth, List.getD_cons_zero, List.getD_cons_succ]
  · exact g8_fsub8 (g8_fsub8 (g8_fsub8 (g8_tm _ _) (g8_tm _ _)) (g8_tm _ _)) (g8_tm _ _)
  · exact g8_fsub8 (g8_add (g8_add (g8_tm _ _) (g8_tm _ _)) (g8_tm _ _)) (g8_tm _ _)
  · exact g8_add (g8_add (g8_fsub8 (g8_tm _ _) (g8_tm _ _)) (g8_tm _ _)) (g8_tm _ _)
  · exact g8_add (g8_fsub8 (g8_add (g8_tm _ _) (g8_tm _ _)) (g8_tm _ _)) (g8_tm _ _)

/-- `W(p) = A ⊗ (1, p)` -/
def Wq (A : ℝ × ℝ × ℝ × ℝ) (a b c : ℝ) : ℝ × ℝ × ℝ × ℝ := qmulR A.1 A.2.1 A.2.2.1 A.2.2.2 1 a b c

/-- the `i`-th component (`1 ≤ i ≤ 3`) -/
def Wi (W : ℝ × ℝ × ℝ × ℝ) (i : Fin 3) : ℝ := [W.2.1, W.2.2.1, W.2.2.2].getD i 0

/-- one step: two signs of the corner give the two inequalities -/
theorem corner_ineq {r1 : ℤ} {r2 : ℕ} (hr2 : (0 : ℝ) < r2) {d : ℝ} (hd : 0 < d) {W0 Wj : ℝ} {a0 aj : FE}
    (g0 : G8 a0) (gj : G8 aj) (e0 : tv a0 = d * W0) (ej : tv aj = d * Wj)
    (hm : tsg (fsub8 (fsmul r1 a0) (fsmul (r2 : ℤ) aj)) ≥ 0) (hl : tsg (fadd (fsmul r1 a0) (fsmul (r2 : ℤ) aj)) ≥ 0) :
    0 ≤ ratR (r1, r2) * W0 - Wj ∧ 0 ≤ ratR (r1, r2) * W0 + Wj := by
  have a1 := tsg_nonneg hm
  have a2 := tsg_nonneg hl
  rw [tv_fsub8 (g8_smul _ g0) (g8_smul _ gj), tv_smul, tv_smul, e0, ej] at a1
  rw [tv_add (g8_smul _ g0) (g8_smul _ gj), tv_smul, tv_smul, e0, ej] at a2
  have b1 : 0 ≤ (r1 : ℝ) * W0 - r2 * Wj := by
    have : 0 ≤ d * ((r1 : ℝ) * W0 - r2 * Wj) := by push_cast at a1; nlinarith
    exact (mul_nonneg_iff_of_pos_left hd).1 this
  have b2 : 0 ≤ (r1 : ℝ) * W0 + r2 * Wj := by
    have : 0 ≤ d * ((r1 : ℝ) * W0 + r2 * Wj) := by push_cast at a2; nlinarith
    exact (mul_nonneg_iff_of_pos_left hd).1 this
  have e : ratR (r1, r2) * W0 = (r1 : ℝ) * W0 / r2 := by unfold ratR; ring
  rw [e]
  constructor
  · rw [div_sub' (ne_of_gt hr2)]; exact div_nonneg (by linarith) hr2.le
  · rw [div_add' _ _ _ (ne_of_gt hr2)]; exact div_nonneg (by linarith) hr2.le

/-- the corners of the cube from `cubeOkX` (real form) -/
theorem cube_corners {tK : TubeX} {tY : Tube} (h : cubeOkX tK tY = true) {A : ℝ × ℝ × ℝ × ℝ}
    (hA : qv (aQ tK tY) = A) :
    ∀ a b c : ℝ, (a = ratR tY.r0 ∨ a = -ratR tY.r0) → (b = ratR tY.r0 ∨ b = -ratR tY.r0) →
      (c = ratR tY.r0 ∨ c = -ratR tY.r0) →
      0 < (Wq A a b c).1 ∧ ∀ i : Fin 3, 0 ≤ ratR tK.r0 * (Wq A a b c).1 - Wi (Wq A a b c) i ∧
        0 ≤ ratR tK.r0 * (Wq A a b c).1 + Wi (Wq A a b c) i := by
  simp only [cubeOkX, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hrY, hrK⟩, _⟩, hall⟩ := h
  have hrd : (0 : ℝ) < tY.r0.2 := by exact_mod_cast hrY
  have hrk : (0 : ℝ) < tK.r0.2 := by exact_mod_cast hrK
  intro a b c ha hb hc
  obtain ⟨sx, hsx, rfl⟩ : ∃ sx : ℤ, (sx = 1 ∨ sx = -1) ∧ a = sx * ratR tY.r0 := by
    rcases ha with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨sy, hsy, rfl⟩ : ∃ sy : ℤ, (sy = 1 ∨ sy = -1) ∧ b = sy * ratR tY.r0 := by
    rcases hb with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨sz, hsz, rfl⟩ : ∃ sz : ℤ, (sz = 1 ∨ sz = -1) ∧ c = sz * ratR tY.r0 := by
    rcases hc with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  set wq := qmT (aQ tK tY) [tI tY.r0.2, tI (sx * tY.r0.1), tI (sy * tY.r0.1), tI (sz * tY.r0.1)] with hwq
  have h1 : tsg (nth wq 0 tz) = 1 ∧
      (tsg (fsub8 (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq 1 tz))) ≥ 0 ∧
        tsg (fadd (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq 1 tz))) ≥ 0) ∧
      (tsg (fsub8 (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq 2 tz))) ≥ 0 ∧
        tsg (fadd (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq 2 tz))) ≥ 0) ∧
      (tsg (fsub8 (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq 3 tz))) ≥ 0 ∧
        tsg (fadd (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq 3 tz))) ≥ 0) := by
    have mem : ∀ s : ℤ, (s = 1 ∨ s = -1) → s ∈ ([1, -1] : List ℤ) := by
      intro s hs; rcases hs with rfl | rfl <;> simp
    have hx := List.all_eq_true.1 hall sx (mem sx hsx)
    have hy := List.all_eq_true.1 hx sy (mem sy hsy)
    have hz := List.all_eq_true.1 hy sz (mem sz hsz)
    rw [← hwq] at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at hz
    exact hz
  obtain ⟨p0, ⟨m1, l1⟩, ⟨m2, l2⟩, ⟨m3, l3⟩⟩ := h1
  -- the value of the corner
  have hv := qmT_val (aQ tK tY) [tI tY.r0.2, tI (sx * tY.r0.1), tI (sy * tY.r0.1), tI (sz * tY.r0.1)]
  rw [← hwq, hA] at hv
  have hq : qv [tI tY.r0.2, tI (sx * tY.r0.1), tI (sy * tY.r0.1), tI (sz * tY.r0.1)]
      = (((tY.r0.2 : ℤ) : ℝ), ((sx * tY.r0.1 : ℤ) : ℝ), ((sy * tY.r0.1 : ℤ) : ℝ), ((sz * tY.r0.1 : ℤ) : ℝ)) := by
    simp only [qv, nth, List.getD_cons_zero, List.getD_cons_succ, tv_tI]
  rw [hq] at hv
  have hlin : qmulR A.1 A.2.1 A.2.2.1 A.2.2.2 ((tY.r0.2 : ℤ) : ℝ) ((sx * tY.r0.1 : ℤ) : ℝ) ((sy * tY.r0.1 : ℤ) : ℝ)
      ((sz * tY.r0.1 : ℤ) : ℝ) = ((tY.r0.2 : ℝ) * (Wq A (sx * ratR tY.r0) (sy * ratR tY.r0) (sz * ratR tY.r0)).1,
        (tY.r0.2 : ℝ) * (Wq A (sx * ratR tY.r0) (sy * ratR tY.r0) (sz * ratR tY.r0)).2.1,
        (tY.r0.2 : ℝ) * (Wq A (sx * ratR tY.r0) (sy * ratR tY.r0) (sz * ratR tY.r0)).2.2.1,
        (tY.r0.2 : ℝ) * (Wq A (sx * ratR tY.r0) (sy * ratR tY.r0) (sz * ratR tY.r0)).2.2.2) := by
    have hrd0 : (tY.r0.2 : ℝ) ≠ 0 := ne_of_gt hrd
    simp only [Wq, qmulR, ratR, Prod.mk.injEq]; push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  rw [hlin] at hv
  simp only [qv, Prod.mk.injEq] at hv
  obtain ⟨v0, v1, v2, v3⟩ := hv
  have g := g8_qmT (aQ tK tY) [tI tY.r0.2, tI (sx * tY.r0.1), tI (sy * tY.r0.1), tI (sz * tY.r0.1)]
  rw [← hwq] at g
  have pos := tsg_pos p0
  rw [v0] at pos
  refine ⟨(mul_pos_iff_of_pos_left hrd).1 pos, fun i => ?_⟩
  have hr0 : tK.r0 = (tK.r0.1, tK.r0.2) := rfl
  rw [hr0]
  fin_cases i
  · exact corner_ineq hrk hrd (g 0 (by norm_num)) (g 1 (by norm_num)) v0 v1 m1 l1
  · exact corner_ineq hrk hrd (g 0 (by norm_num)) (g 2 (by norm_num)) v0 v2 m2 l2
  · exact corner_ineq hrk hrd (g 0 (by norm_num)) (g 3 (by norm_num)) v0 v3 m3 l3

/-- `q ⊗ (1, w / w₀) = (|q|² / w₀) · (y ⊗ (1, p))` for `w = (q̄ ⊗ y) ⊗ (1, p)` -/
theorem key_alg (k0 k1 k2 k3 y0 y1 y2 y3 p1 p2 p3 : ℝ)
    (h : (qmulR (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).1 (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).2.1
      (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).2.2.1 (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).2.2.2 1 p1 p2 p3).1 ≠ 0) :
    let W := qmulR (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).1 (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).2.1
      (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).2.2.1 (qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3).2.2.2 1 p1 p2 p3
    let N := k0 ^ 2 + k1 ^ 2 + k2 ^ 2 + k3 ^ 2
    qmulR k0 k1 k2 k3 1 (W.2.1 / W.1) (W.2.2.1 / W.1) (W.2.2.2 / W.1) =
      (N / W.1 * (qmulR y0 y1 y2 y3 1 p1 p2 p3).1, N / W.1 * (qmulR y0 y1 y2 y3 1 p1 p2 p3).2.1,
       N / W.1 * (qmulR y0 y1 y2 y3 1 p1 p2 p3).2.2.1, N / W.1 * (qmulR y0 y1 y2 y3 1 p1 p2 p3).2.2.2) := by
  intro W N
  have hid : qmulR k0 k1 k2 k3 W.1 W.2.1 W.2.2.1 W.2.2.2 =
      (N * (qmulR y0 y1 y2 y3 1 p1 p2 p3).1, N * (qmulR y0 y1 y2 y3 1 p1 p2 p3).2.1,
       N * (qmulR y0 y1 y2 y3 1 p1 p2 p3).2.2.1, N * (qmulR y0 y1 y2 y3 1 p1 p2 p3).2.2.2) := by
    simp only [W, N, qmulR, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have h' : W.1 ≠ 0 := h
  generalize W = w at hid h' ⊢
  obtain ⟨w0, w1, w2, w3⟩ := w
  simp only [qmulR, Prod.mk.injEq] at hid h' ⊢
  obtain ⟨e0, e1, e2, e3⟩ := hid
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination e0
  · field_simp; linear_combination e1
  · field_simp; linear_combination e2
  · field_simp; linear_combination e3

/-- **The cube.** A rotation of `q_Y ⊗ (1, p)`, `|pᵢ| ≤ r₀`, is a rotation of `q_K ⊗ (1, p')`, `|p'ᵢ| ≤ r₀'`. -/
theorem cube_bridge {tK : TubeX} {tY : Tube} (hc : cubeOkX tK tY = true) (htK : tubeG tK)
    (hq4 : tY.q.length = 4) (hq2 : tY.q.all (·.length == 2) = true)
    {p1 p2 p3 : ℝ} (hp1 : |p1| ≤ ratR tY.r0) (hp2 : |p2| ≤ ratR tY.r0) (hp3 : |p3| ≤ ratR tY.r0)
    {R : PackLean.Formal.PolyLP.M3} (hR : QRotT R (PackLean.Formal.DTLocalBox.qcT tY p1 p2 p3)) :
    ∃ p1' p2' p3' : ℝ, |p1'| ≤ ratR tK.r0 ∧ |p2'| ≤ ratR tK.r0 ∧ |p3'| ≤ ratR tK.r0 ∧
      QRotT R (qcX tK p1' p2' p3') := by
  set k0 := qa tK 0; set k1 := qa tK 1; set k2 := qa tK 2; set k3 := qa tK 3
  set y0 := PackLean.Formal.DTLocalBox.qa tY 0; set y1 := PackLean.Formal.DTLocalBox.qa tY 1
  set y2 := PackLean.Formal.DTLocalBox.qa tY 2; set y3 := PackLean.Formal.DTLocalBox.qa tY 3
  set A := qmulR k0 (-k1) (-k2) (-k3) y0 y1 y2 y3 with hAdef
  have hA : qv (aQ tK tY) = A := by
    unfold aQ
    rw [qmT_val]
    have e1 : qv [nth tK.q 0 tz, fneg (nth tK.q 1 tz), fneg (nth tK.q 2 tz), fneg (nth tK.q 3 tz)] = (k0, -k1, -k2, -k3) := by
      simp only [qv, nth, List.getD_cons_zero, List.getD_cons_succ, tv_fneg]; rfl
    have e2 : qv ((List.range 4).map (fun i => emb (nth tY.q i []))) = (y0, y1, y2, y3) := by
      simp only [qv]
      rw [qY_val hq4 hq2 (by norm_num : 0 < 4), qY_val hq4 hq2 (by norm_num : 1 < 4), qY_val hq4 hq2 (by norm_num : 2 < 4),
        qY_val hq4 hq2 (by norm_num : 3 < 4)]
    rw [e1, e2]
  have hcor := cube_corners hc hA
  have hr := (abs_nonneg p1).trans hp1
  -- the affine functionals on the cube
  have lowc : ∀ F : ℝ → ℝ → ℝ → ℝ,
      (∀ x y z, F x y z = F 0 0 0 + (F 1 0 0 - F 0 0 0) * x + (F 0 1 0 - F 0 0 0) * y + (F 0 0 1 - F 0 0 0) * z) →
      (∀ a b c : ℝ, (a = ratR tY.r0 ∨ a = -ratR tY.r0) → (b = ratR tY.r0 ∨ b = -ratR tY.r0) →
        (c = ratR tY.r0 ∨ c = -ratR tY.r0) → 0 ≤ F a b c) → 0 ≤ F p1 p2 p3 := by
    intro F hF hcF
    obtain ⟨a, b, c, ha, hb, hc', hle⟩ := aff3 F hF hp1 hp2 hp3
    exact (hcF a b c ha hb hc').trans hle
  have W0pos : 0 < (Wq A p1 p2 p3).1 := by
    obtain ⟨a, b, c, ha, hb, hc', hle⟩ := aff3 (fun a b c => (Wq A a b c).1)
      (fun x y z => by simp only [Wq, qmulR]; ring) hp1 hp2 hp3
    exact lt_of_lt_of_le (hcor a b c ha hb hc').1 hle
  have Wb : ∀ i : Fin 3, 0 ≤ ratR tK.r0 * (Wq A p1 p2 p3).1 - Wi (Wq A p1 p2 p3) i ∧
      0 ≤ ratR tK.r0 * (Wq A p1 p2 p3).1 + Wi (Wq A p1 p2 p3) i := by
    intro i
    constructor
    · exact lowc (fun a b c => ratR tK.r0 * (Wq A a b c).1 - Wi (Wq A a b c) i)
        (fun x y z => by fin_cases i <;> simp only [Wq, Wi, qmulR, List.getD_cons_zero, List.getD_cons_succ] <;> ring)
        (fun a b c ha hb hc' => ((hcor a b c ha hb hc').2 i).1)
    · exact lowc (fun a b c => ratR tK.r0 * (Wq A a b c).1 + Wi (Wq A a b c) i)
        (fun x y z => by fin_cases i <;> simp only [Wq, Wi, qmulR, List.getD_cons_zero, List.getD_cons_succ] <;> ring)
        (fun a b c ha hb hc' => ((hcor a b c ha hb hc').2 i).2)
  set W := Wq A p1 p2 p3 with hW
  have bnd : ∀ i : Fin 3, |Wi W i / W.1| ≤ ratR tK.r0 := by
    intro i
    obtain ⟨b1, b2⟩ := Wb i
    rw [abs_div, abs_of_pos W0pos, div_le_iff₀ W0pos, abs_le]
    constructor <;> linarith
  refine ⟨W.2.1 / W.1, W.2.2.1 / W.1, W.2.2.2 / W.1, bnd 0, bnd 1, bnd 2, ?_⟩
  -- `q_K ⊗ (1, w / w₀) = (|q_K|² / w₀) · (q_Y ⊗ (1, p))`
  set N := k0 ^ 2 + k1 ^ 2 + k2 ^ 2 + k3 ^ 2 with hN
  have hNpos : 0 < N := by
    rcases lt_or_eq_of_le (show 0 ≤ N by positivity) with h | h
    · exact h
    · exfalso
      have z0 : k0 = 0 := by nlinarith [sq_nonneg k0, sq_nonneg k1, sq_nonneg k2, sq_nonneg k3]
      have z1 : k1 = 0 := by nlinarith [sq_nonneg k0, sq_nonneg k1, sq_nonneg k2, sq_nonneg k3]
      have z2 : k2 = 0 := by nlinarith [sq_nonneg k0, sq_nonneg k1, sq_nonneg k2, sq_nonneg k3]
      have z3 : k3 = 0 := by nlinarith [sq_nonneg k0, sq_nonneg k1, sq_nonneg k2, sq_nonneg k3]
      have : W.1 = 0 := by
        simp only [hW, Wq, hAdef, qmulR, z0, z1, z2, z3]; ring
      linarith
  have hl : 0 < N / W.1 := div_pos hNpos W0pos
  have key : qcX tK (W.2.1 / W.1) (W.2.2.1 / W.1) (W.2.2.2 / W.1) =
      (N / W.1 * (PackLean.Formal.DTLocalBox.qcT tY p1 p2 p3).1, N / W.1 * (PackLean.Formal.DTLocalBox.qcT tY p1 p2 p3).2.1,
       N / W.1 * (PackLean.Formal.DTLocalBox.qcT tY p1 p2 p3).2.2.1,
       N / W.1 * (PackLean.Formal.DTLocalBox.qcT tY p1 p2 p3).2.2.2) :=
    key_alg k0 k1 k2 k3 y0 y1 y2 y3 p1 p2 p3 (ne_of_gt W0pos)
  rw [key]
  exact qrot_smul hR hl

/-! ## 5. The parallelogram -/

/-- the K coordinates of a chart point `(X, Y)` (Cramer) -/
def uK (tK : TubeX) (X Y : ℝ) : ℝ :=
  ((tK.dl * X - tv (nth tK.p0 0 tz)) * (nth tK.w 1 0 : ℤ) - (nth tK.w 0 0 : ℤ) * (tK.dl * Y - tv (nth tK.p0 1 tz))) /
    tv (detK tK)
def wK (tK : TubeX) (X Y : ℝ) : ℝ :=
  (tv (nth tK.d 0 tz) * (tK.dl * Y - tv (nth tK.p0 1 tz)) - tv (nth tK.d 1 tz) * (tK.dl * X - tv (nth tK.p0 0 tz))) /
    tv (detK tK)

theorem g8_detK {tK : TubeX} (ht : tubeG tK) : G8 (detK tK) :=
  g8_fsub8 (g8_smul _ (ht.2.2.1 0)) (g8_smul _ (ht.2.2.1 1))

theorem tv_detK {tK : TubeX} (ht : tubeG tK) :
    tv (detK tK) = (nth tK.w 1 0 : ℤ) * tv (nth tK.d 0 tz) - (nth tK.w 0 0 : ℤ) * tv (nth tK.d 1 tz) := by
  rw [detK, tv_fsub8 (g8_smul _ (ht.2.2.1 0)) (g8_smul _ (ht.2.2.1 1)), tv_smul, tv_smul]

/-- the point of the K tube at its own coordinates -/
theorem uwK_point {tK : TubeX} (ht : tubeG tK) (hd : tv (detK tK) ≠ 0) (X Y : ℝ) :
    tXx tK (uK tK X Y) (wK tK X Y) = X ∧ tYx tK (uK tK X Y) (wK tK X Y) = Y := by
  have hL : (tK.dl : ℝ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have e := tv_detK ht
  constructor
  · simp only [tXx, uK, wK]
    rw [e] at hd ⊢
    field_simp
    ring
  · simp only [tYx, uK, wK]
    rw [e] at hd ⊢
    field_simp
    ring

theorem g8_dQ {tK : TubeX} (ht : tubeG tK) (tY : Tube) (U W : Rat2) (i : ℕ) : G8 (dQ tK tY U W i) :=
  g8_fsub8 (g8_tI _) (g8_smul _ (ht.2.1 i))

/-- the corner of the tube of way Y (`tX`, `tY` at `(U, W)`) times `M = dl_Y·U.den·W.den` -/
def cA (tY : Tube) (U W : Rat2) (i : ℕ) : ℤ := nth tY.p0 i 0 * U.2 * W.2 + U.1 * nth tY.d i 0 * W.2 + W.1 * nth tY.w i 0 * U.2

theorem tv_dQ {tK : TubeX} (ht : tubeG tK) (tY : Tube) (U W : Rat2) (i : ℕ) :
    tv (dQ tK tY U W i) = (tK.dl : ℝ) * (cA tY U W i : ℝ) - ((tY.dl : ℤ) * U.2 * W.2 : ℤ) * tv (nth tK.p0 i tz) := by
  rw [dQ, tv_fsub8 (g8_tI _) (g8_smul _ (ht.2.1 i)), tv_tI, tv_smul]
  simp only [cA]
  push_cast; ring

theorem cA_val (tY : Tube) (U W : Rat2) (hU : 0 < U.2) (hW : 0 < W.2) (hdl : 0 < tY.dl) :
    PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W) = (cA tY U W 0 : ℝ) / ((tY.dl : ℤ) * U.2 * W.2 : ℤ) ∧
    PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W) = (cA tY U W 1 : ℝ) / ((tY.dl : ℤ) * U.2 * W.2 : ℤ) := by
  have hU' : (U.2 : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hW' : (W.2 : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hd' : (tY.dl : ℝ) ≠ 0 := by exact_mod_cast hdl.ne'
  constructor <;> simp only [PackLean.Formal.DTLocalBox.tX, PackLean.Formal.DTLocalBox.tY, cA, ratR] <;> push_cast <;>
    field_simp <;> ring

/-- the K coordinates at a corner: `nuQ / Mdet` and `nwQ / Mdet` -/
theorem corner_uw {tK : TubeX} (ht : tubeG tK) (hd : tv (detK tK) ≠ 0) (tY : Tube) (U W : Rat2) (hU : 0 < U.2)
    (hW : 0 < W.2) (hdl : 0 < tY.dl) :
    uK tK (PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W)) (PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W))
      = tv (nuQ tK tY U W) / tv (fsmul ((tY.dl : Int) * U.2 * W.2) (detK tK)) ∧
    wK tK (PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W)) (PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W))
      = tv (nwQ tK tY U W) / tv (fsmul ((tY.dl : Int) * U.2 * W.2) (detK tK)) := by
  obtain ⟨ex, ey⟩ := cA_val tY U W hU hW hdl
  have hM : ((((tY.dl : ℤ) * U.2 * W.2 : ℤ)) : ℝ) ≠ 0 := by
    have : (0 : ℤ) < (tY.dl : ℤ) * U.2 * W.2 := by positivity
    exact_mod_cast this.ne'
  rw [ex, ey, tv_smul]
  simp only [nuQ, nwQ]
  rw [tv_fsub8 (g8_smul _ (g8_dQ ht tY U W 0)) (g8_smul _ (g8_dQ ht tY U W 1)), tv_smul, tv_smul,
    tv_fsub8 (g8_tm _ _) (g8_tm _ _), tv_tm, tv_tm, tv_dQ ht, tv_dQ ht]
  set M : ℝ := ((((tY.dl : ℤ) * U.2 * W.2 : ℤ)) : ℝ)
  constructor
  · simp only [uK]; field_simp
  · simp only [wK]; field_simp

/-- `geQ s N b Md` with `s·tv Md > 0`: `b ≤ N / Md` -/
theorem geQ_lo {s : ℤ} {N Md : FE} {b : Rat2} (gN : G8 N) (gM : G8 Md) (hb : 0 < b.2) (hs : 0 < s * tv Md)
    (h : geQ s N b Md = true) : ratR b ≤ tv N / tv Md := by
  unfold geQ at h
  have h1 := tsg_nonneg (of_decide_eq_true h)
  rw [tv_smul, tv_fsub8 (g8_smul _ gN) (g8_smul _ gM), tv_smul, tv_smul] at h1
  have hb' : (0 : ℝ) < b.2 := by exact_mod_cast hb
  have hM : tv Md ≠ 0 := by intro e; rw [e, mul_zero] at hs; exact lt_irrefl _ hs
  have : 0 ≤ (s * tv Md) * (b.2 * (tv N / tv Md - ratR b)) := by
    have e : (s * tv Md) * (b.2 * (tv N / tv Md - ratR b)) = s * (b.2 * tv N - b.1 * tv Md) := by
      unfold ratR; field_simp
    rw [e]; exact h1
  have := (mul_nonneg_iff_of_pos_left hs).1 this
  have := (mul_nonneg_iff_of_pos_left hb').1 this
  linarith

/-- `geQ (−s) N b Md` with `s·tv Md > 0`: `N / Md ≤ b` -/
theorem geQ_hi {s : ℤ} {N Md : FE} {b : Rat2} (gN : G8 N) (gM : G8 Md) (hb : 0 < b.2) (hs : 0 < s * tv Md)
    (h : geQ (-s) N b Md = true) : tv N / tv Md ≤ ratR b := by
  unfold geQ at h
  have h1 := tsg_nonneg (of_decide_eq_true h)
  rw [tv_smul, tv_fsub8 (g8_smul _ gN) (g8_smul _ gM), tv_smul, tv_smul] at h1
  have hb' : (0 : ℝ) < b.2 := by exact_mod_cast hb
  have hM : tv Md ≠ 0 := by intro e; rw [e, mul_zero] at hs; exact lt_irrefl _ hs
  have : 0 ≤ (s * tv Md) * (b.2 * (ratR b - tv N / tv Md)) := by
    have e : (s * tv Md) * (b.2 * (ratR b - tv N / tv Md)) = ((-s : ℤ) : ℝ) * (b.2 * tv N - b.1 * tv Md) := by
      unfold ratR; push_cast; field_simp; ring
    rw [e]; exact h1
  have := (mul_nonneg_iff_of_pos_left hs).1 this
  have := (mul_nonneg_iff_of_pos_left hb').1 this
  linarith

/-- **The parallelogram.** A point of the parallelogram of way Y is a point of the wide K parallelogram. -/
theorem inside_bridge {tK : TubeX} {tY : Tube} (hi : insideOkX tK tY = true) (ht : tubeG tK)
    (hK1 : 0 < tK.ulo.2) (hK2 : 0 < tK.uhi.2) (hK3 : 0 < tK.r0.2)
    {uu ww : ℝ} (hu1 : ratR tY.ulo ≤ uu) (hu2 : uu ≤ ratR tY.uhi) (hw : |ww| ≤ ratR tY.r0) :
    ∃ u' w' : ℝ, ratR tK.ulo ≤ u' ∧ u' ≤ ratR tK.uhi ∧ |w'| ≤ ratR tK.r0 ∧
      tXx tK u' w' = PackLean.Formal.DTLocalBox.tX tY uu ww ∧ tYx tK u' w' = PackLean.Formal.DTLocalBox.tY tY uu ww := by
  simp only [insideOkX, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨⟨hsd, hdl⟩, hlo⟩, hhi⟩, hr0⟩, hall⟩ := hi
  set s := sdetK tK
  have hsdet : 0 < (s : ℝ) * tv (detK tK) := by
    have := tsg_pos hsd; rwa [tv_smul] at this
  have hd : tv (detK tK) ≠ 0 := by intro e; rw [e, mul_zero] at hsdet; exact lt_irrefl _ hsdet
  -- the corners
  have corner : ∀ U ∈ [tY.ulo, tY.uhi], ∀ W ∈ [((-tY.r0.1, tY.r0.2) : Rat2), tY.r0],
      ratR tK.ulo ≤ uK tK (PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W)) (PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W)) ∧
      uK tK (PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W)) (PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W)) ≤ ratR tK.uhi ∧
      -ratR tK.r0 ≤ wK tK (PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W)) (PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W)) ∧
      wK tK (PackLean.Formal.DTLocalBox.tX tY (ratR U) (ratR W)) (PackLean.Formal.DTLocalBox.tY tY (ratR U) (ratR W)) ≤ ratR tK.r0 := by
    intro U hU W hW
    have hU2 : 0 < U.2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hU; rcases hU with rfl | rfl <;> assumption
    have hW2 : 0 < W.2 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hW; rcases hW with rfl | rfl <;> exact hr0
    have hc := List.all_eq_true.1 (List.all_eq_true.1 hall U hU) W hW
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    obtain ⟨eu, ew⟩ := corner_uw ht hd tY U W hU2 hW2 hdl
    have gM : G8 (fsmul ((tY.dl : Int) * U.2 * W.2) (detK tK)) := g8_smul _ (g8_detK ht)
    have gu : G8 (nuQ tK tY U W) := g8_fsub8 (g8_smul _ (g8_dQ ht tY U W 0)) (g8_smul _ (g8_dQ ht tY U W 1))
    have gw : G8 (nwQ tK tY U W) := g8_fsub8 (g8_tm _ _) (g8_tm _ _)
    have hs : 0 < (s : ℝ) * tv (fsmul ((tY.dl : Int) * U.2 * W.2) (detK tK)) := by
      rw [tv_smul]
      have : (0 : ℝ) < (((tY.dl : Int) * U.2 * W.2 : ℤ) : ℝ) := by
        have : (0 : ℤ) < (tY.dl : ℤ) * U.2 * W.2 := by positivity
        exact_mod_cast this
      nlinarith
    rw [eu, ew]
    refine ⟨geQ_lo gu gM hK1 hs c1, geQ_hi gu gM hK2 hs c2, ?_, geQ_hi gw gM hK3 hs c4⟩
    have := geQ_lo gw gM (b := (-tK.r0.1, tK.r0.2)) hK3 hs c3
    rwa [ratR_neg] at this
  -- the general point
  have aff : ∀ F : ℝ → ℝ → ℝ, (∀ X Y, F X Y = F 0 0 + (F 1 0 - F 0 0) * X + (F 0 1 - F 0 0) * Y) →
      (∀ a b, (a = ratR tY.ulo ∨ a = ratR tY.uhi) → (b = -ratR tY.r0 ∨ b = ratR tY.r0) → 0 ≤ F a b) →
      0 ≤ F uu ww := fun F hF hc => aff2 F hF ⟨hu1, hu2⟩ (abs_le.1 hw) hc
  have cor : ∀ a b, (a = ratR tY.ulo ∨ a = ratR tY.uhi) → (b = -ratR tY.r0 ∨ b = ratR tY.r0) →
      ratR tK.ulo ≤ uK tK (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) ∧
      uK tK (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) ≤ ratR tK.uhi ∧
      -ratR tK.r0 ≤ wK tK (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) ∧
      wK tK (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) ≤ ratR tK.r0 := by
    intro a b ha hb
    obtain ⟨U, hU, rfl⟩ : ∃ U ∈ [tY.ulo, tY.uhi], a = ratR U := by
      rcases ha with rfl | rfl
      · exact ⟨tY.ulo, by simp, rfl⟩
      · exact ⟨tY.uhi, by simp, rfl⟩
    obtain ⟨W, hW, rfl⟩ : ∃ W ∈ [((-tY.r0.1, tY.r0.2) : Rat2), tY.r0], b = ratR W := by
      rcases hb with rfl | rfl
      · exact ⟨(-tY.r0.1, tY.r0.2), by simp, by rw [ratR_neg]⟩
      · exact ⟨tY.r0, by simp, rfl⟩
    exact corner U hU W hW
  have hlin : ∀ (G : ℝ → ℝ → ℝ) (c : ℝ), (G = fun X Y => uK tK X Y) ∨ (G = fun X Y => wK tK X Y) →
      ∀ X Y, (fun a b => G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) X Y =
        (fun a b => G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 0 +
        ((fun a b => G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 1 0 -
          (fun a b => G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 0) * X +
        ((fun a b => G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 1 -
          (fun a b => G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 0) * Y := by
    intro G c hG X Y
    rcases hG with rfl | rfl <;>
      simp only [uK, wK, PackLean.Formal.DTLocalBox.tX, PackLean.Formal.DTLocalBox.tY] <;> ring
  have hneg : ∀ (G : ℝ → ℝ → ℝ) (c : ℝ), (G = fun X Y => uK tK X Y) ∨ (G = fun X Y => wK tK X Y) →
      ∀ X Y, (fun a b => -G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) X Y =
        (fun a b => -G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 0 +
        ((fun a b => -G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 1 0 -
          (fun a b => -G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 0) * X +
        ((fun a b => -G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 1 -
          (fun a b => -G (PackLean.Formal.DTLocalBox.tX tY a b) (PackLean.Formal.DTLocalBox.tY tY a b) + c) 0 0) * Y := by
    intro G c hG X Y
    rcases hG with rfl | rfl <;>
      simp only [uK, wK, PackLean.Formal.DTLocalBox.tX, PackLean.Formal.DTLocalBox.tY] <;> ring
  have b1 := aff _ (hlin _ (-ratR tK.ulo) (Or.inl rfl)) (fun a b ha hb => by
    have := (cor a b ha hb).1; (try simp only); linarith)
  have b2 := aff _ (hneg _ (ratR tK.uhi) (Or.inl rfl)) (fun a b ha hb => by
    have := (cor a b ha hb).2.1; (try simp only); linarith)
  have b3 := aff _ (hlin _ (ratR tK.r0) (Or.inr rfl)) (fun a b ha hb => by
    have := (cor a b ha hb).2.2.1; (try simp only); linarith)
  have b4 := aff _ (hneg _ (ratR tK.r0) (Or.inr rfl)) (fun a b ha hb => by
    have := (cor a b ha hb).2.2.2; (try simp only); linarith)
  try simp only at b1 b2 b3 b4
  obtain ⟨px, py⟩ := uwK_point ht hd (PackLean.Formal.DTLocalBox.tX tY uu ww) (PackLean.Formal.DTLocalBox.tY tY uu ww)
  exact ⟨_, _, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, px, py⟩

end

end PackLean.A9q.LocalXBridge
