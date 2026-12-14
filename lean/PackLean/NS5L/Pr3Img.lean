import PackLean.NS5L.Pr3Near
import PackLean.NS5L.Pr3ImgD.Run
import PackLean.NS5L.TreeWSound
import PackLean.NS5L.Pt3

/-!
# NS5L 段 5：pr3l3 の近傍の葉 N を像の座標へ移す（L8・L9、2026-12-05）

設計 `plan/NS5L_design.md` 22 節。側面の木の近傍の葉 `N k`（`NearR 49 1000 L̃ₖ q'`）から、面 0 が中心を内側に置く
（`g.symm 0 0 < inr 3`）を示す。`TreeWSound.side0_of_treeW` の仮定 `hnear` を埋める（`pr3_hnear`）。

1. **L8**（`near_exact`・`nearMatOk_sound`）：`V = q̄* ⊗ G ⊗ q' ⊗ Hₘ` は `V₀ > 0`・`20 |Vᵢ| ≤ V₀`。
   `L̃ₖ q' = P V / ν`（`P = L̃ₖ·(逆向きの列)`、`ν > 0`）で、`P` は `p·diag(1, −1, −1, 1)` に相対 10⁻⁶ で近い
   （`Pr3ImgCore.nearMatOk`、カーネルの検査）。
2. **L9**（`near_image`）：`q = q* ⊗ (1, V/V₀)` は `G ⊗ q' ⊗ Hₘ` の正の倍なので、その回転は
   `P_G · R' · Q_m`（`P_G` は立方体の回転、`Q_m` は `Hₘ` の回転）。`P_G` は置き方を移し（`Sym.transfer`）、
   `Q_m = ε·diag(1, σ₁, σ₂)·Rz(60°)` は NS5 の頂点を Lean の角柱の頂点の `ε` 倍へ移す（`pw_mem`）。
   `Pr3Near.near_core` の 6 本の仮定と結論を、この形に書き直す（`img_ineq`）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core PackLean.NS5L.Pr3Root
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise

noncomputable section

/-! ## 1. L8 の算術 -/

/-- 符号 `(1, −1, −1, 1)`。 -/
def ddN (i : ℕ) : ℝ := if i = 0 ∨ i = 3 then 1 else -1

theorem ddN_0 : ddN 0 = 1 := by norm_num [ddN]
theorem ddN_1 : ddN 1 = -1 := by norm_num [ddN]
theorem ddN_2 : ddN 2 = -1 := by norm_num [ddN]
theorem ddN_3 : ddN 3 = 1 := by norm_num [ddN]

/-- **L8 の算術。** `U = P V`、`P` は `p·diag(1, −1, −1, 1)` に相対 10⁻⁶ で近い。`U₀ > 0`・`1000 |Uᵢ| < 49 U₀` なら
`V₀ > 0`・`20 |Vᵢ| ≤ V₀`。 -/
theorem near_exact {Pr : ℕ → ℕ → ℝ} {V0 V1 V2 V3 U0 U1 U2 U3 : ℝ}
    (e0 : U0 = Pr 0 0 * V0 + Pr 0 1 * V1 + Pr 0 2 * V2 + Pr 0 3 * V3)
    (e1 : U1 = Pr 1 0 * V0 + Pr 1 1 * V1 + Pr 1 2 * V2 + Pr 1 3 * V3)
    (e2 : U2 = Pr 2 0 * V0 + Pr 2 1 * V1 + Pr 2 2 * V2 + Pr 2 3 * V3)
    (e3 : U3 = Pr 3 0 * V0 + Pr 3 1 * V1 + Pr 3 2 * V2 + Pr 3 3 * V3)
    (hp : 0 < Pr 0 0)
    (hP : ∀ i j, i < 4 → j < 4 →
      |Pr i j - (if i = j then ddN i * Pr 0 0 else 0)| ≤ Pr 0 0 / 1000000)
    (h0 : 0 < U0) (h1 : |1000 * U1| < 49 * U0) (h2 : |1000 * U2| < 49 * U0)
    (h3 : |1000 * U3| < 49 * U0) :
    0 < V0 ∧ 20 * |V1| ≤ V0 ∧ 20 * |V2| ≤ V0 ∧ 20 * |V3| ≤ V0 := by
  obtain ⟨p, hpe⟩ : ∃ p, p = Pr 0 0 := ⟨_, rfl⟩
  rw [← hpe] at hp hP e0
  have off : ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ v : ℝ,
      -(p / 1000000 * |v|) ≤ Pr i j * v ∧ Pr i j * v ≤ p / 1000000 * |v| := by
    intro i j hi hj hij v
    have := hP i j hi hj
    rw [if_neg hij, sub_zero] at this
    have h := mul_le_mul_of_nonneg_right this (abs_nonneg v)
    rw [← abs_mul] at h
    exact abs_le.1 h
  have dg : ∀ i, i < 4 → ∀ v : ℝ,
      -(p / 1000000 * |v|) ≤ (Pr i i - ddN i * p) * v ∧ (Pr i i - ddN i * p) * v ≤ p / 1000000 * |v| := by
    intro i hi v
    have := hP i i hi hi
    rw [if_pos rfl] at this
    have h := mul_le_mul_of_nonneg_right this (abs_nonneg v)
    rw [← abs_mul] at h
    exact abs_le.1 h
  have B01 := off 0 1 (by norm_num) (by norm_num) (by norm_num) V1
  have B02 := off 0 2 (by norm_num) (by norm_num) (by norm_num) V2
  have B03 := off 0 3 (by norm_num) (by norm_num) (by norm_num) V3
  have B10 := off 1 0 (by norm_num) (by norm_num) (by norm_num) V0
  have B12 := off 1 2 (by norm_num) (by norm_num) (by norm_num) V2
  have B13 := off 1 3 (by norm_num) (by norm_num) (by norm_num) V3
  have B20 := off 2 0 (by norm_num) (by norm_num) (by norm_num) V0
  have B21 := off 2 1 (by norm_num) (by norm_num) (by norm_num) V1
  have B23 := off 2 3 (by norm_num) (by norm_num) (by norm_num) V3
  have B30 := off 3 0 (by norm_num) (by norm_num) (by norm_num) V0
  have B31 := off 3 1 (by norm_num) (by norm_num) (by norm_num) V1
  have B32 := off 3 2 (by norm_num) (by norm_num) (by norm_num) V2
  have D1 := dg 1 (by norm_num) V1
  have D2 := dg 2 (by norm_num) V2
  have D3 := dg 3 (by norm_num) V3
  rw [ddN_1] at D1
  rw [ddN_2] at D2
  rw [ddN_3] at D3
  have n0 : 0 ≤ p * |V0| := mul_nonneg hp.le (abs_nonneg _)
  have n1 : 0 ≤ p * |V1| := mul_nonneg hp.le (abs_nonneg _)
  have n2 : 0 ≤ p * |V2| := mul_nonneg hp.le (abs_nonneg _)
  have n3 : 0 ≤ p * |V3| := mul_nonneg hp.le (abs_nonneg _)
  obtain ⟨l1, u1⟩ := abs_lt.1 h1
  obtain ⟨l2, u2⟩ := abs_lt.1 h2
  obtain ⟨l3, u3⟩ := abs_lt.1 h3
  have c1 : 1000 * (p * |V1|) <
      49 * (p * V0) + 1049 / 1000000 * (p * |V0| + p * |V1| + p * |V2| + p * |V3|) := by
    rcases abs_cases V1 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V1| = p * V1 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B10.1, B10.2, D1.1, D1.2, B12.1, B12.2,
        B13.1, B13.2]
    · have hm : p * |V1| = p * -V1 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B10.1, B10.2, D1.1, D1.2, B12.1, B12.2,
        B13.1, B13.2]
  have c2 : 1000 * (p * |V2|) <
      49 * (p * V0) + 1049 / 1000000 * (p * |V0| + p * |V1| + p * |V2| + p * |V3|) := by
    rcases abs_cases V2 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V2| = p * V2 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B20.1, B20.2, D2.1, D2.2, B21.1, B21.2,
        B23.1, B23.2]
    · have hm : p * |V2| = p * -V2 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B20.1, B20.2, D2.1, D2.2, B21.1, B21.2,
        B23.1, B23.2]
  have c3 : 1000 * (p * |V3|) <
      49 * (p * V0) + 1049 / 1000000 * (p * |V0| + p * |V1| + p * |V2| + p * |V3|) := by
    rcases abs_cases V3 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V3| = p * V3 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B30.1, B30.2, D3.1, D3.2, B31.1, B31.2,
        B32.1, B32.2]
    · have hm : p * |V3| = p * -V3 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B30.1, B30.2, D3.1, D3.2, B31.1, B31.2,
        B32.1, B32.2]
  have x0 : 0 < p * V0 := by
    rcases abs_cases V0 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V0| = p * V0 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2]
    · have hm : p * |V0| = p * -V0 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2]
  have hV0 : 0 < V0 := (mul_pos_iff_of_pos_left hp).1 x0
  have hm0 : p * |V0| = p * V0 := by rw [abs_of_pos hV0]
  refine ⟨hV0, ?_, ?_, ?_⟩
  · have : p * (20 * |V1|) ≤ p * V0 := by linarith
    exact le_of_mul_le_mul_left this hp
  · have : p * (20 * |V2|) ≤ p * V0 := by linarith
    exact le_of_mul_le_mul_left this hp
  · have : p * (20 * |V3|) ≤ p * V0 := by linarith
    exact le_of_mul_le_mul_left this hp

/-! ## 2. 像の行列の検査の意味 -/

/-- 整数の四元数（実数へ）。 -/
def gQ (G : List ℤ) : Fin 4 → ℝ :=
  ![((G.getD 0 0 : ℤ) : ℝ), ((G.getD 1 0 : ℤ) : ℝ), ((G.getD 2 0 : ℤ) : ℝ), ((G.getD 3 0 : ℤ) : ℝ)]

/-- 単位の四元数。 -/
def eQ : ℕ → Fin 4 → ℝ
  | 0 => ![((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]
  | 1 => ![((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]
  | 2 => ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]
  | _ => ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)]

/-- `Hₘ`。 -/
def Hq (r : ℝ) : ℕ → Fin 4 → ℝ
  | 0 => ![r, 0, 0, 1]
  | 1 => ![0, r, -1, 0]
  | 2 => ![0, 1, r, 0]
  | _ => ![-1, 0, 0, r]

/-- 逆向きの列 `cⱼ = (Ḡ ⊗ (q* ⊗ eⱼ)) ⊗ H̄ₘ`。 -/
def colR (X : RX) (G : List ℤ) (m j : ℕ) : Fin 4 → ℝ :=
  qm (qm (qc (gQ G)) (qm X.qStar (eQ j))) (qc (Hq X.r m))

/-- `Pᵢⱼ = (L̃ の行 i)·cⱼ`。 -/
def pR (X : RX) (L G : List ℤ) (m i j : ℕ) : ℝ := linE (nRow L i) (colR X G m j)

theorem zero_mem (C : ℝ) : IvMem (C * 0) ⟨0, 0⟩ := by simp [IvMem]

theorem qs_mem {b : NB} {X : RX} (h : InNB b X) : QMem (b.C : ℝ) X.qStar b.qs :=
  ⟨one_mem b, h.x, h.y, h.z⟩

theorem hq_mem {b : NB} {X : RX} (h : InNB b X) : ∀ m : ℕ, QMem (b.C : ℝ) (Hq X.r m) (b.hq m)
  | 0 => ⟨h.r, zero_mem _, zero_mem _, one_mem b⟩
  | 1 => ⟨zero_mem _, h.r, neg_mem (one_mem b), zero_mem _⟩
  | 2 => ⟨zero_mem _, one_mem b, h.r, zero_mem _⟩
  | _ + 3 => ⟨neg_mem (one_mem b), zero_mem _, zero_mem _, h.r⟩

theorem eq_mem (b : NB) : ∀ j : ℕ, QMem (b.C : ℝ) (eQ j) (b.eq j)
  | 0 => iqInt_mem rfl 1 0 0 0
  | 1 => iqInt_mem rfl 0 1 0 0
  | 2 => iqInt_mem rfl 0 0 1 0
  | _ + 3 => iqInt_mem rfl 0 0 0 1

theorem col_mem {b : NB} {X : RX} (hC0 : 0 < b.C) (h : InNB b X) (G : List ℤ) (m j : ℕ) :
    QMem (b.C : ℝ) (colR X G m j) (colI b G m j) :=
  iqMul_mem rfl hC0
    (iqMul_mem rfl hC0 (iqConj_mem (iqInt_mem rfl _ _ _ _)) (iqMul_mem rfl hC0 (qs_mem h) (eq_mem b j)))
    (iqConj_mem (hq_mem h m))

theorem p_mem {b : NB} {X : RX} (hC0 : 0 < b.C) (h : InNB b X) (L G : List ℤ) (m i j : ℕ) :
    IvMem ((b.C : ℝ) * pR X L G m i j) (pI b L G m i j) :=
  rowDot_mem (col_mem hC0 h G m j) _ _ _ _

theorem pEnt_sound {C p x : ℝ} (hC : 0 < C) {I00 I : Iv} (h00 : IvMem (C * p) I00)
    (hx : IvMem (C * x) I) (i j : ℕ) (h : pEnt I00.lo I00.hi i j I = true) :
    |x - (if i = j then ddN i * p else 0)| ≤ p / 1000000 := by
  obtain ⟨a1, a2⟩ := h00
  obtain ⟨b1, b2⟩ := hx
  have fin : ∀ y : ℝ, C * y ≤ C * (p / 1000000) → -(C * (p / 1000000)) ≤ C * y →
      |y| ≤ p / 1000000 := fun y u l =>
    abs_le.2 ⟨le_of_mul_le_mul_left (by linarith : C * -(p / 1000000) ≤ C * y) hC,
      le_of_mul_le_mul_left u hC⟩
  unfold pEnt at h
  unfold ddN
  split_ifs at h ⊢ with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c1, c2⟩ := h
    have c1' : (1000000 : ℝ) * ((I.hi : ℝ) - I00.lo) ≤ I00.lo := by exact_mod_cast c1
    have c2' : (1000000 : ℝ) * ((I00.hi : ℝ) - I.lo) ≤ I00.lo := by exact_mod_cast c2
    apply fin <;> linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c1, c2⟩ := h
    have c1' : (1000000 : ℝ) * (-(I.lo : ℝ) - I00.lo) ≤ I00.lo := by exact_mod_cast c1
    have c2' : (1000000 : ℝ) * ((I00.hi : ℝ) + I.hi) ≤ I00.lo := by exact_mod_cast c2
    apply fin <;> linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c1, c2⟩ := h
    have c1' : (1000000 : ℝ) * (I.hi : ℝ) ≤ I00.lo := by exact_mod_cast c1
    have c2' : -(I00.lo : ℝ) ≤ 1000000 * (I.lo : ℝ) := by exact_mod_cast c2
    rw [sub_zero]
    apply fin <;> linarith

theorem nearMatOk_sound {b : NB} {X : RX} (hC0 : 0 < b.C) (h : InNB b X) {L G : List ℤ} {m : ℕ}
    (hok : nearMatOk b L G m = true) :
    0 < pR X L G m 0 0 ∧ ∀ i j, i < 4 → j < 4 →
      |pR X L G m i j - (if i = j then ddN i * pR X L G m 0 0 else 0)| ≤ pR X L G m 0 0 / 1000000 := by
  have hC : (0 : ℝ) < (b.C : ℝ) := by exact_mod_cast hC0
  simp only [nearMatOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have m00 := p_mem hC0 h L G m 0 0
  refine ⟨?_, fun i j hi hj => ?_⟩
  · have : (0 : ℝ) < ((pI b L G m 0 0).lo : ℝ) := by exact_mod_cast h1
    exact (mul_pos_iff_of_pos_left hC).1 (lt_of_lt_of_le this m00.1)
  · exact pEnt_sound hC m00 (p_mem hC0 h L G m i j) i j
      (allBelow_sound (allBelow_sound h2 i hi) j hj)

/-! ## 3. 立方体の回転 -/

theorem qN_gQ (G : List ℤ) : qN (gQ G) = ((normOfQ G : ℤ) : ℝ) := by
  simp only [qN, gQ, normOfQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

theorem qM_gQ (G : List ℤ) (i j : Fin 3) :
    qM (gQ G) i j = (((rotOfQ (G.getD 0 0) (G.getD 1 0) (G.getD 2 0) (G.getD 3 0)).getD
      (3 * i.val + j.val) 0 : ℤ) : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [qM, gQ, rotOfQ] <;> ring

theorem cubeOk_sound {G P : List ℤ} (h : cubeOk G P = true) :
    0 < qN (gQ G) ∧ symM P ∈ Gc ∧ ∀ i j, qM (gQ G) i j = qN (gQ G) * symM P i j := by
  simp only [cubeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [qN_gQ]; exact_mod_cast h1, symOk_sound h2, fun i j => ?_⟩
  have hk : 3 * i.val + j.val < 9 := by
    have := i.isLt; have := j.isLt; omega
  have e := allBelow_sound h3 _ hk
  simp only [decide_eq_true_eq] at e
  rw [qM_gQ, qN_gQ, e]
  push_cast
  rfl

/-! ## 4. Lean の角柱の頂点と `Hₘ` の回転 -/

theorem mem_prism3 {y : E3} (h0 : y 0 ≤ √3 / 6) (h1 : -1 / 2 * y 0 + √3 / 2 * y 1 ≤ √3 / 6)
    (h2 : -1 / 2 * y 0 + -(√3 / 2) * y 1 ≤ √3 / 6) (h3 : |y 2| ≤ 3 / 2) : y ∈ prism 3 3 := by
  refine ⟨fun k => ?_, h3⟩
  have hk := trig3 k
  rw [Prod.ext_iff] at hk
  obtain ⟨hc, hs⟩ := hk
  rw [inr3]
  simp only [Nat.cast_ofNat] at hc hs ⊢
  rw [hc, hs]
  fin_cases k <;> simp <;> linarith

/-- 座標の `2√3` 倍が `(w₀, w₁, w₂)` の点。 -/
def pw (w0 w1 w2 : ℝ) : E3 := WithLp.toLp 2 ![w0 * √3 / 6, w1 * √3 / 6, w2 * √3 / 6]

theorem pw_mem {w0 w1 w2 : ℝ} (h01 : (w0 = 1 ∧ (w1 = √3 ∨ w1 = -√3)) ∨ (w0 = -2 ∧ w1 = 0))
    (h2 : w2 = 3 * √3 ∨ w2 = -(3 * √3)) : pw w0 w1 w2 ∈ prism 3 3 := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h4 : (√3 : ℝ) * √3 * √3 = 3 * √3 := by rw [h3]
  have hp : (0 : ℝ) < √3 := by positivity
  have e0 : pw w0 w1 w2 0 = w0 * √3 / 6 := rfl
  have e1 : pw w0 w1 w2 1 = w1 * √3 / 6 := rfl
  have e2 : pw w0 w1 w2 2 = w2 * √3 / 6 := rfl
  apply mem_prism3
  · rw [e0]
    rcases h01 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  · rw [e0, e1]
    rcases h01 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · rw [e0, e1]
    rcases h01 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · rw [e2, abs_le]
    rcases h2 with rfl | rfl <;> constructor <;> linarith

theorem box_pw {R : M3} {t : Fin 3 → ℝ} {s : ℝ}
    (hbox : ∀ y ∈ prism 3 3, ∀ i, |R i 0 * y 0 + R i 1 * y 1 + R i 2 * y 2 + t i| ≤ s / 2)
    {w0 w1 w2 : ℝ} (hm : pw w0 w1 w2 ∈ prism 3 3) (i : Fin 3) :
    |R i 0 * w0 + R i 1 * w1 + R i 2 * w2 + 2 * √3 * t i| ≤ √3 * s := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h' : |R i 0 * (w0 * √3 / 6) + R i 1 * (w1 * √3 / 6) + R i 2 * (w2 * √3 / 6) + t i| ≤ s / 2 :=
    hbox _ hm i
  have e : R i 0 * w0 + R i 1 * w1 + R i 2 * w2 + 2 * √3 * t i
      = 2 * √3 * (R i 0 * (w0 * √3 / 6) + R i 1 * (w1 * √3 / 6) + R i 2 * (w2 * √3 / 6) + t i) := by
    linear_combination (-(R i 0 * w0 + R i 1 * w1 + R i 2 * w2) / 3) * h3
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 2 * √3 * |R i 0 * (w0 * √3 / 6) + R i 1 * (w1 * √3 / 6) + R i 2 * (w2 * √3 / 6) + t i|
      ≤ 2 * √3 * (s / 2) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = √3 * s := by ring

theorem motion_box {K : Set E3} {s : ℝ} (hs0 : 0 ≤ s) (g : Motion) (hin : g '' K ⊆ s • cube) :
    ∀ y ∈ K, ∀ i, |rotMat g i 0 * y 0 + rotMat g i 1 * y 1 + rotMat g i 2 * y 2 + g 0 i| ≤ s / 2 := by
  intro y hy i
  have := abs_le_of_mem_smul_cube hs0 (hin ⟨y, hy, rfl⟩) i
  rwa [motion_apply_coord, Fin.sum_univ_three] at this

/-- `ε·diag(1, σ₁, σ₂)·Rz(60°)`。 -/
def Qs (ε σ1 σ2 r : ℝ) : M3 :=
  !![ε / 2, -(ε * r) / 2, 0; ε * σ1 * r / 2, ε * σ1 / 2, 0; 0, 0, ε * σ2]

def sgE (m : ℕ) : ℝ := if m < 2 then 1 else -1
def sg1 (m : ℕ) : ℝ := if m = 0 ∨ m = 3 then 1 else -1
def sg2 (m : ℕ) : ℝ := if m = 0 ∨ m = 2 then 1 else -1

theorem sgE_pm (m : ℕ) : sgE m = 1 ∨ sgE m = -1 := by unfold sgE; split_ifs <;> simp
theorem sg1_pm (m : ℕ) : sg1 m = 1 ∨ sg1 m = -1 := by unfold sg1; split_ifs <;> simp
theorem sg2_pm (m : ℕ) : sg2 m = 1 ∨ sg2 m = -1 := by unfold sg2; split_ifs <;> simp

theorem qN_Hq {r : ℝ} (hr : r * r = 3) (m : ℕ) (hm : m < 4) : qN (Hq r m) = 4 := by
  interval_cases m <;> simp [qN, Hq] <;> linarith

theorem qM_Hq {r : ℝ} (hr : r * r = 3) (m : ℕ) (hm : m < 4) (i j : Fin 3) :
    qM (Hq r m) i j = 4 * Qs (sgE m) (sg1 m) (sg2 m) r i j := by
  interval_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [qM, Hq, Qs, sgE, sg1, sg2] <;> first | ring1 | linarith

/-- 像の座標の回転と並進。 -/
def imgR (ε σ1 σ2 : ℝ) (R : M3) : M3 := R * Qs ε σ1 σ2 √3
def imgT (ε : ℝ) (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => -(ε * (2 * √3) * t i)

/-- **L9 の不等式。** `near_core` の 6 本の仮定と、結論の式の書き直し。 -/
theorem img_ineq {ε σ1 σ2 : ℝ} (hε : ε = 1 ∨ ε = -1) (h1 : σ1 = 1 ∨ σ1 = -1) (h2 : σ2 = 1 ∨ σ2 = -1)
    {R : M3} {t : Fin 3 → ℝ} {s : ℝ}
    (hbox : ∀ y ∈ prism 3 3, ∀ i, |R i 0 * y 0 + R i 1 * y 1 + R i 2 * y 2 + t i| ≤ s / 2) :
    (-imgR ε σ1 σ2 R 0 0 - √3 * imgR ε σ1 σ2 R 0 1 + 3 * √3 * imgR ε σ1 σ2 R 0 2 - imgT ε t 0 ≤ √3 * s) ∧
    (imgT ε t 0 - (2 * imgR ε σ1 σ2 R 0 0 - 3 * √3 * imgR ε σ1 σ2 R 0 2) ≤ √3 * s) ∧
    (2 * imgR ε σ1 σ2 R 2 0 + 3 * √3 * imgR ε σ1 σ2 R 2 2 - imgT ε t 2 ≤ √3 * s) ∧
    (imgT ε t 2 - (-imgR ε σ1 σ2 R 2 0 + √3 * imgR ε σ1 σ2 R 2 1 - 3 * √3 * imgR ε σ1 σ2 R 2 2)
      ≤ √3 * s) ∧
    (imgT ε t 2 - (-imgR ε σ1 σ2 R 2 0 - √3 * imgR ε σ1 σ2 R 2 1 - 3 * √3 * imgR ε σ1 σ2 R 2 2)
      ≤ √3 * s) ∧
    (imgT ε t 1 - (-imgR ε σ1 σ2 R 1 0 + √3 * imgR ε σ1 σ2 R 1 1 + 3 * √3 * imgR ε σ1 σ2 R 1 2)
      ≤ √3 * s) ∧
    ((imgR ε σ1 σ2 R 0 0 - √3 * imgR ε σ1 σ2 R 0 1) * imgT ε t 0
        + (imgR ε σ1 σ2 R 1 0 - √3 * imgR ε σ1 σ2 R 1 1) * imgT ε t 1
        + (imgR ε σ1 σ2 R 2 0 - √3 * imgR ε σ1 σ2 R 2 1) * imgT ε t 2
      = -(4 * √3) * (R 0 0 * t 0 + R 1 0 * t 1 + R 2 0 * t 2)) := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have E : ∀ i, imgR ε σ1 σ2 R i 0 = R i 0 * (ε / 2) + R i 1 * (ε * σ1 * √3 / 2) ∧
      imgR ε σ1 σ2 R i 1 = R i 0 * (-(ε * √3) / 2) + R i 1 * (ε * σ1 / 2) ∧
      imgR ε σ1 σ2 R i 2 = R i 2 * (ε * σ2) := by
    intro i
    refine ⟨?_, ?_, ?_⟩ <;> simp [imgR, Qs, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨e00, e01, e02⟩ := E 0
  obtain ⟨e10, e11, e12⟩ := E 1
  obtain ⟨e20, e21, e22⟩ := E 2
  have T : ∀ i, imgT ε t i = -(ε * (2 * √3) * t i) := fun i => rfl
  have s1 : σ1 * √3 = √3 ∨ σ1 * √3 = -√3 := by
    rcases h1 with rfl | rfl
    · left; ring
    · right; ring
  have s1' : -σ1 * √3 = √3 ∨ -σ1 * √3 = -√3 := by
    rcases h1 with rfl | rfl
    · right; ring
    · left; ring
  have s2 : 3 * σ2 * √3 = 3 * √3 ∨ 3 * σ2 * √3 = -(3 * √3) := by
    rcases h2 with rfl | rfl
    · left; ring
    · right; ring
  have s2' : -(3 * σ2 * √3) = 3 * √3 ∨ -(3 * σ2 * √3) = -(3 * √3) := by
    rcases h2 with rfl | rfl
    · right; ring
    · left; ring
  have P4 := abs_le.1 (box_pw hbox (pw_mem (Or.inl ⟨rfl, s1'⟩) s2) 0)
  have P1 := abs_le.1 (box_pw hbox (pw_mem (Or.inl ⟨rfl, s1⟩) s2') 0)
  have P0 := abs_le.1 (box_pw hbox (pw_mem (Or.inl ⟨rfl, s1⟩) s2) 2)
  have P3 := abs_le.1 (box_pw hbox (pw_mem (Or.inr ⟨rfl, rfl⟩) s2') 2)
  have P5 := abs_le.1 (box_pw hbox (pw_mem (Or.inl ⟨rfl, s1'⟩) s2') 2)
  have P2 := abs_le.1 (box_pw hbox (pw_mem (Or.inr ⟨rfl, rfl⟩) s2) 1)
  have q0 : R 0 0 * (√3 * √3) = R 0 0 * 3 := by rw [h3]
  have q1 : R 1 0 * (√3 * √3) = R 1 0 * 3 := by rw [h3]
  have q2 : R 2 0 * (√3 * √3) = R 2 0 * 3 := by rw [h3]
  have c0 : R 0 0 * t 0 * (√3 * √3 * √3) = R 0 0 * t 0 * (3 * √3) := by rw [h3]
  have c1 : R 1 0 * t 1 * (√3 * √3 * √3) = R 1 0 * t 1 * (3 * √3) := by rw [h3]
  have c2 : R 2 0 * t 2 * (√3 * √3 * √3) = R 2 0 * t 2 * (3 * √3) := by rw [h3]
  simp only [e00, e01, e02, e10, e11, e12, e20, e21, e22, T]
  rcases hε with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [P4.1, P4.2]
    · linarith [P1.1, P1.2]
    · linarith [P0.1, P0.2]
    · linarith [P3.1, P3.2]
    · linarith [P5.1, P5.2]
    · linarith [P2.1, P2.2]
    · linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [P4.1, P4.2]
    · linarith [P1.1, P1.2]
    · linarith [P0.1, P0.2]
    · linarith [P3.1, P3.2]
    · linarith [P5.1, P5.2]
    · linarith [P2.1, P2.2]
    · linarith

/-! ## 5. 逆向きの列 -/

theorem lin_col (A S V B : Fin 4 → ℝ) (a : Fin 4) :
    qm (qm A (qm S V)) B a = V 0 * qm (qm A (qm S (eQ 0))) B a + V 1 * qm (qm A (qm S (eQ 1))) B a
      + V 2 * qm (qm A (qm S (eQ 2))) B a + V 3 * qm (qm A (qm S (eQ 3))) B a := by
  fin_cases a <;> simp [qm_0, qm_1, qm_2, qm_3, eQ] <;> ring

theorem inv_id (S A q H : Fin 4 → ℝ) :
    qm (qm (qc A) (qm S (qm (qc S) (qm A (qm q H))))) (qc H) = (qN S * qN A * qN H) • q := by
  rw [qm_conj_cancel, qm_smul_right, qm_conj_cancel', qm_smul_left, qm_smul_left,
    qm_conj_cancel_right, smul_smul, smul_smul]

theorem scale_abs {ν x y : ℝ} (hν : 0 < ν) (h : |1000 * x| < 49 * y) :
    |1000 * (ν * x)| < 49 * (ν * y) := by
  rw [show 1000 * (ν * x) = ν * (1000 * x) by ring, abs_mul, abs_of_pos hν]
  calc ν * |1000 * x| < ν * (49 * y) := mul_lt_mul_of_pos_left h hν
    _ = 49 * (ν * y) := by ring

/-! ## 6. 像 1 つ -/

/-- **像 1 つの近傍の定理。** 像の検査 `imgOk` に合格した `(L, G, P, m)` について、回転の置き方 `g`（辺 `s < s*` の
容器の中）のチャート 0 の四元数が `NearR 49 1000 L` を満たせば、面 0 が中心を内側に置く。 -/
theorem near_image {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Sh √3 z) {L G P : List ℤ} {m : ℕ}
    (hok : imgOk Pr3NearD.nb L G P m = true) (g : Motion) (hg : IsProper g)
    (hin : g '' prism 3 3 ⊆ s • cube) (den : ℝ) (u : Fin 3 → ℝ)
    (hC : Charts.ChartPt (rotMat g) den 0 u) (hn : NearR 49 1000 L (qv den u)) :
    g.symm 0 0 < inr 3 := by
  have hX : InNB Pr3NearD.nb (rootX z) := root_inNB hl hu
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : (0 : ℝ) < √3 := by positivity
  simp only [imgOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hm, hcube⟩, hmat⟩ := hok
  obtain ⟨hNG, hPGc, hMG⟩ := cubeOk_sound hcube
  obtain ⟨g1, hg1, hin1, hsy, hrot⟩ := transfer hg hin hPGc
  obtain ⟨hN', hrq⟩ := chart_facts hC
  obtain ⟨q', hq'⟩ : ∃ q', q' = qv den u := ⟨_, rfl⟩
  rw [← hq'] at hN' hrq hn
  have hN'q : 0 < qN q' := by rw [qN_eq_quadE]; exact hN'
  have hMq : ∀ i j, qM q' i j = qN q' * rotMat g i j := fun i j => by
    rw [qM_eq_quadE, qN_eq_quadE]; exact hrq i j
  have hNs : 0 < qN (rootX z).qStar := by
    show (0 : ℝ) < 1 ^ 2 + (rootX z).x ^ 2 + (rootX z).y ^ 2 + (rootX z).z ^ 2
    positivity
  have hNH : qN (Hq √3 m) = 4 := qN_Hq h3 m hm
  obtain ⟨Y, hY⟩ : ∃ Y, Y = qm (gQ G) (qm q' (Hq √3 m)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = qm (qc (rootX z).qStar) Y := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = qN (rootX z).qStar * qN (gQ G) * qN (Hq √3 m) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by
    rw [hν, hNH]; exact mul_pos (mul_pos hNs hNG) (by norm_num)
  -- 逆向き：ν q' = Σ Vⱼ cⱼ
  have hinv : qm (qm (qc (gQ G)) (qm (rootX z).qStar V)) (qc (Hq √3 m)) = ν • q' := by
    rw [hV, hY, hν]; exact inv_id _ _ _ _
  have hq : ∀ a : Fin 4, ν * q' a = V 0 * colR (rootX z) G m 0 a + V 1 * colR (rootX z) G m 1 a
      + V 2 * colR (rootX z) G m 2 a + V 3 * colR (rootX z) G m 3 a := by
    intro a
    have := congrFun hinv a
    rw [lin_col] at this
    exact this.symm
  have hU : ∀ i, ν * linE (nRow L i) q' = pR (rootX z) L G m i 0 * V 0 + pR (rootX z) L G m i 1 * V 1
      + pR (rootX z) L G m i 2 * V 2 + pR (rootX z) L G m i 3 * V 3 := by
    intro i
    simp only [pR, linE]
    linear_combination ((nRow L i 0 : ℤ) : ℝ) * hq 0 + ((nRow L i 1 : ℤ) : ℝ) * hq 1
      + ((nRow L i 2 : ℤ) : ℝ) * hq 2 + ((nRow L i 3 : ℤ) : ℝ) * hq 3
  -- L8
  obtain ⟨hp0, hP⟩ := nearMatOk_sound nb_C_pos hX hmat
  obtain ⟨hn0, hni⟩ := hn
  have a1 : |1000 * linE (nRow L 1) q'| < 49 * linE (nRow L 0) q' := by
    have := hni 0; push_cast at this; exact this
  have a2 : |1000 * linE (nRow L 2) q'| < 49 * linE (nRow L 0) q' := by
    have := hni 1; push_cast at this; exact this
  have a3 : |1000 * linE (nRow L 3) q'| < 49 * linE (nRow L 0) q' := by
    have := hni 2; push_cast at this; exact this
  obtain ⟨hV0, hV1, hV2, hV3⟩ := near_exact (hU 0) (hU 1) (hU 2) (hU 3) hp0 hP (mul_pos hν0 hn0)
    (scale_abs hν0 a1) (scale_abs hν0 a2) (scale_abs hν0 a3)
  -- u = V/V₀
  have dv : ∀ w : ℝ, 20 * |w| ≤ V 0 → |w / V 0| ≤ 1 / 20 := by
    intro w hw
    rw [abs_div, abs_of_pos hV0, div_le_div_iff₀ hV0 (by norm_num)]
    linarith
  have halg := root_alg hl hu hf ![V 1 / V 0, V 2 / V 0, V 3 / V 0] (by
    intro i
    fin_cases i
    · exact dv _ hV1
    · exact dv _ hV2
    · exact dv _ hV3)
  have hq1 : (![1, V 1 / V 0, V 2 / V 0, V 3 / V 0] : Fin 4 → ℝ) = (1 / V 0) • V := by
    apply q_ext
    · show (1 : ℝ) = 1 / V 0 * V 0
      field_simp
    · show V 1 / V 0 = 1 / V 0 * V 1
      ring
    · show V 2 / V 0 = 1 / V 0 * V 2
      ring
    · show V 3 / V 0 = 1 / V 0 * V 3
      ring
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = qN (rootX z).qStar / V 0 := ⟨_, rfl⟩
  have hcc0 : 0 < cc := by rw [hcc]; exact div_pos hNs hV0
  have hqq : qm (rootX z).qStar ![1, V 1 / V 0, V 2 / V 0, V 3 / V 0] = cc • Y := by
    have e := qm_conj_cancel (rootX z).qStar Y
    rw [← hV] at e
    rw [hq1, qm_smul_right, e, smul_smul, hcc]
    congr 1
    ring
  -- 回転の行列
  have hMY : ∀ i j, qM Y i j
      = qN (gQ G) * (qN q' * 4) * imgR (sgE m) (sg1 m) (sg2 m) (rotMat g1) i j := by
    intro i j
    have e1 : qM (gQ G) = qN (gQ G) • symM P := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hMG i j
    have e2 : qM q' = qN q' • rotMat g := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hMq i j
    have e3 : qM (Hq √3 m) = (4 : ℝ) • Qs (sgE m) (sg1 m) (sg2 m) √3 := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; exact qM_Hq h3 m hm i j
    rw [hY, qM_mul, qM_mul, e1, e2, e3, imgR, hrot]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc]
    ring
  have hNY : qN Y = qN (gQ G) * (qN q' * 4) := by rw [hY, qN_mul, qN_mul, hNH]
  obtain ⟨N, hNd⟩ : ∃ N, N = cc ^ 2 * (qN (gQ G) * (qN q' * 4)) := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNd]; exact mul_pos (pow_pos hcc0 2) (mul_pos hNG (mul_pos hN'q (by norm_num)))
  have hNe : (rootX z).nn (V 1 / V 0) (V 2 / V 0) (V 3 / V 0) = N := by
    rw [nn_eq, hqq, qN_smul, hNY, hNd]
  have hM : ∀ i j, (rootX z).mM (V 1 / V 0) (V 2 / V 0) (V 3 / V 0) i j
      = N * imgR (sgE m) (sg1 m) (sg2 m) (rotMat g1) i j := by
    intro i j
    rw [mM_eq, hqq, qM_smul, hMY, hNd]; ring
  -- 6 本の不等式と結論
  obtain ⟨i1, i2, i3, i4, i5, i6, iden⟩ := img_ineq (sgE_pm m) (sg1_pm m) (sg2_pm m)
    (motion_box hs0 g1 hin1)
  have fin := near_core (rootX z) hr0 (a := V 1 / V 0) (b := V 2 / V 0) (c := V 3 / V 0) halg hNpos hNe
    (imgR (sgE m) (sg1 m) (sg2 m) (rotMat g1)) hM hs (imgT (sgE m) (g1 0)) i1 i2 i3 i4 i5 i6
  have fin' : -(4 * √3) * (rotMat g1 0 0 * g1 0 0 + rotMat g1 1 0 * g1 0 1 + rotMat g1 2 0 * g1 0 2)
      < 2 := by
    rw [← iden]; exact fin
  rw [← hsy, symm_zero_coord, Fin.sum_univ_three, inr3]
  by_contra hc
  rw [not_lt] at hc
  have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 4 * √3)
  linarith

/-! ## 7. 近傍の葉の仮定 `hnear` -/

set_option maxRecDepth 100000 in
theorem nearsL_length : Pr3l3Side.nearsL.length = 192 := by decide +kernel

/-- **`side0_of_treeW` の仮定 `hnear`。** 側面の木の近傍の葉 `N k` では、面 0 が中心を内側に置く。 -/
theorem pr3_hnear {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < Sh √3 z) :
    ∀ (k : ℕ) (g : Motion) (u : Fin 3 → ℝ), IsProper g → g '' prism 3 3 ⊆ s • cube →
      Charts.ChartPt (rotMat g) Pr3l3Side.cfg.base.den 0 u →
      NearR Pr3l3Side.cfg.rn Pr3l3Side.cfg.rd (Pr3l3Side.cfg.nears.getD k [])
        (qv Pr3l3Side.cfg.base.den u) → g.symm 0 0 < inr 3 := by
  intro k g u hg hin hC hn
  by_cases hk : k < 192
  · have hok := allBelow_sound Pr3ImgD.imgs_ok k hk
    exact near_image hl hu hf hs0 hs hok g hg hin _ u hC hn
  · have e : Pr3l3Side.cfg.nears.getD k [] = [] := by
      show Pr3l3Side.nearsL.getD k [] = []
      rw [List.getD_eq_default]
      rw [nearsL_length]; omega
    rw [e] at hn
    have := hn.1
    simp [linE, nRow] at this

end

end PackLean.NS5L
