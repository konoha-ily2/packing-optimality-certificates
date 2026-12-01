import PackLean.A9q.KChecks
import PackLean.Formal.TetReduction
import PackLean.Formal.SpecEq

/-!
# A9q stage 2: the exact upper bound of dodintet_n02 (two dodecahedra fit at `s₀`)

Design: `plan/A9q_dodintet_eq_design.md` §3.2 (5); the Python check is
`pp/global_opt/d45x_dodintet_upper.py` (way X, `NOTES_dodintet.md` §10.2).  Everything is exact in the
integer tower `ℤ[φ][√c₁][√c₃]` (`Tower.lean`) with the data of `KData.lean` (`R0, T0` for the piece 0,
`R1, T1` for the piece 1, `c0`):

* `e5`: an element `a + b√5` of `ℚ(√5)` (the vertex format of `dodVerts`) in the tower (`e5_toR`).
* `rotM R`: the real matrix `entry R i j / den`; **`rotM_SO`**: `orthOk R` (`KChecks.rot_orth`) and
  `detOk R` give `rotM R ∈ SO(3)` (the real statement of `rot_orth`).
* `XT R m Tk l i`: the placed vertex `l` (`R · v_l + t`) times `S = 4 · den R · m · D` in the tower
  (`XT_toR`).
* `rowsOk`: all 20 vertices of both pieces satisfy `b_f · x ≤ c₀` (40 × 4 signs; 16 are tight);
  `planeOk`: the plane through the edge `{3, 15}` of the piece 0 and `{4, 16}` of the piece 1
  (normal `nT = d_a × d_b`) has the piece 0 on one side and the piece 1 on the other.
* **`upper_fitX`**: `Fits dod tet 2 (2√2 · c₀)`; **`upper_fit_s0`**: `Fits dod tet 2 dodintet_s0`
  (with `KChecks.s0expr_eq`, `s0_eq`).
-/

namespace PackLean.A9q.Upper

open PackLean.A9q.Tower PackLean.A9q.KData PackLean.A9q.KChecks
open PackLean.Formal PackLean.Formal.Polytope PackLean.Formal.PolyLP PackLean.Formal.FieldSem
open PackLean.Formal.TetSep (bT)
open scoped Matrix

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## 1. Data in the tower -/

/-- `a + b√5 = (a − b) + 2bφ` in the tower. -/
def e5 (x : List Int) : T := ⟨L1.ofZp ⟨x.getD 0 0 - x.getD 1 0, 2 * x.getD 1 0⟩, L1.ofZp ⟨0, 0⟩⟩

/-- The coordinate `j` of the vertex `l` of `dodVerts` (times 4). -/
def ev (l j : Nat) : T := e5 ((dodVerts.getD l []).getD j [])

/-- The common denominator of `c0`, `T0`, `T1`. -/
def D : Int := 1075326960

/-- The placed vertex `l` of a piece, coordinate `i`, times `S = 4 · den R · m · D`. -/
def XT (R : List KQ) (m : Int) (Tk : List KQ) (l i : Nat) : T :=
  T.add (T.add (T.add (T.smul (m * D) (T.mul (entry R i 0) (ev l 0)))
    (T.smul (m * D) (T.mul (entry R i 1) (ev l 1))))
    (T.smul (m * D) (T.mul (entry R i 2) (ev l 2)))) (T.smul (4 * ((nthK R 0).den : Int) * m) (nthK Tk i).num)

/-- The container rows `b_f` (as `bT`). -/
def BV : List (List Int) := [[-1, -1, -1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]]

def bdot (b : List Int) (X : Nat → T) : T :=
  T.add (T.add (T.smul (b.getD 0 0) (X 0)) (T.smul (b.getD 1 0) (X 1))) (T.smul (b.getD 2 0) (X 2))

/-- `S · c₀ − b · X ≥ 0` for every vertex and every row. -/
def rowsOk (R : List KQ) (m : Int) (Tk : List KQ) : Bool :=
  (List.range 20).all fun l => BV.all fun b =>
    (T.sub (T.smul (4 * ((nthK R 0).den : Int) * m) (nthK c0 0).num) (bdot b (XT R m Tk l))).sgn != -1

def X0 (l i : Nat) : T := XT R0 2 T0 l i
def X1 (l i : Nat) : T := XT R1 1 T1 l i

def da (i : Nat) : T := T.sub (X0 3 i) (X0 15 i)
def db (i : Nat) : T := T.sub (X1 4 i) (X1 16 i)

/-- The normal of the separating plane, `d_a × d_b`. -/
def nT (i : Nat) : T :=
  match i with
  | 0 => T.sub (T.mul (da 1) (db 2)) (T.mul (da 2) (db 1))
  | 1 => T.sub (T.mul (da 2) (db 0)) (T.mul (da 0) (db 2))
  | _ => T.sub (T.mul (da 0) (db 1)) (T.mul (da 1) (db 0))

def ndot (X : Nat → T) : T := T.add (T.add (T.mul (nT 0) (X 0)) (T.mul (nT 1) (X 1))) (T.mul (nT 2) (X 2))

/-- The piece 1 below the plane through the vertex 3 of the piece 0, the piece 0 above it. -/
def planeOk : Bool :=
  [nT 0, nT 1, nT 2].any (fun e => e.sgn != 0) &&
  (List.range 20).all (fun l => (T.sub (ndot (X0 3)) (ndot (X1 l))).sgn != -1) &&
  (List.range 20).all (fun l => (T.sub (ndot (X0 l)) (ndot (X0 3))).sgn != -1)

/-- The determinant of the entries. -/
def det3 (R : List KQ) : T :=
  let e := entry R
  T.add (T.sub (T.mul (e 0 0) (T.sub (T.mul (e 1 1) (e 2 2)) (T.mul (e 1 2) (e 2 1))))
    (T.mul (e 0 1) (T.sub (T.mul (e 1 0) (e 2 2)) (T.mul (e 1 2) (e 2 0)))))
    (T.mul (e 0 2) (T.sub (T.mul (e 1 0) (e 2 1)) (T.mul (e 1 1) (e 2 0))))

def detOk (R : List KQ) : Bool := decide (det3 R = T.ofInt (((nthK R 0).den : Int) ^ 3))

/-! ## 2. The checks (kernel) -/

theorem rows0 : rowsOk R0 2 T0 = true := by decide +kernel
theorem rows1 : rowsOk R1 1 T1 = true := by decide +kernel
theorem plane_ok : planeOk = true := by decide +kernel
theorem det_ok : detOk R0 = true ∧ detOk R1 = true := by decide +kernel
theorem dens : (nthK R0 0).den = 60 ∧ (nthK R1 0).den = 120 := ⟨rfl, rfl⟩

/-! ## 3. Real values -/

noncomputable section

theorem e5_toR (a b : Int) : (e5 [a, b]).toR = fval [5] [a, b] := by
  rw [PackLean.Formal.Polytope.fval_five]
  simp [e5, T.toR, L1.toR_ofZp, Zp.toR, phi]
  ring

theorem verts_len : ∀ l < 20, ∀ j < 3, ((dodVerts.getD l []).getD j []).length = 2 := by decide

theorem ev_toR {l j : Nat} (hl : l < 20) (hj : j < 3) :
    (ev l j).toR = fval [5] ((dodVerts.getD l []).getD j []) := by
  obtain ⟨a, b, h⟩ := List.length_eq_two.1 (verts_len l hl j hj)
  unfold ev; rw [h, e5_toR]

/-- The real rotation `entry R i j / den`. -/
def rotM (R : List KQ) : M3 := fun i j => (entry R i.val j.val).toR / ((nthK R 0).den : ℝ)

/-- The real translation `num / D`. -/
def tv (Tk : List KQ) : E3 := WithLp.toLp 2 (fun i : Fin 3 => (nthK Tk i.val).num.toR / (D : ℝ))

theorem D_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]

theorem XT_toR (R : List KQ) (m : Int) (Tk : List KQ) {l : Nat} (hl : l < 20) (i : Fin 3)
    (hd : (0 : ℝ) < ((nthK R 0).den : ℝ)) :
    (XT R m Tk l i.val).toR = (4 * ((nthK R 0).den : ℝ) * m * D) * (mv (rotM R) (dodCert.V l) + tv Tk) i := by
  have e0 := ev_toR (j := 0) hl (by norm_num)
  have e1 := ev_toR (j := 1) hl (by norm_num)
  have e2 := ev_toR (j := 2) hl (by norm_num)
  simp only [XT, T.toR_add, T.toR_smul, T.toR_mul, e0, e1, e2]
  simp only [PiLp.add_apply, mv_apply, Fin.sum_univ_three, rotM, tv, Cert.V, vec_apply, Cert.vert,
    dodCert_verts, dodCert_ps, dodCert_dv, ent, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hD := D_pos
  push_cast
  field_simp

/-! ## 4. The rotations are in SO(3) -/

theorem rotM_SO {R : List KQ} (ho : orthOk R = true) (hdet : detOk R = true)
    (hd : 0 < (nthK R 0).den) : rotM R ∈ SO3 := by
  have hdR : (0 : ℝ) < ((nthK R 0).den : ℝ) := by exact_mod_cast hd
  simp only [orthOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  obtain ⟨_, hij⟩ := ho
  have hTT : (rotM R)ᵀ * rotM R = 1 := by
    ext i j
    have hm : ∀ k : Fin 3, k.val ∈ [0, 1, 2] := by intro k; fin_cases k <;> simp
    have h := congrArg T.toR (hij i.val (hm i) j.val (hm j))
    simp only [T.toR_add, T.toR_mul, T.toR_ofInt] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, rotM, Matrix.one_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    by_cases e : i = j
    · subst e
      simp only [ite_true] at h ⊢
      push_cast at h
      field_simp
      linarith
    · have hne : i.val ≠ j.val := fun h => e (Fin.ext h)
      simp only [hne, ite_false, e] at h ⊢
      push_cast at h
      field_simp
      linarith
  have hD : (rotM R).det = 1 := by
    have h := congrArg T.toR (of_decide_eq_true hdet)
    simp only [det3, T.toR_add, T.toR_sub, T.toR_mul, T.toR_ofInt] at h
    rw [Matrix.det_fin_three]
    simp only [rotM, Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast at h
    field_simp
    linarith
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, hD⟩
  simpa [Matrix.star_eq_conjTranspose] using hTT

/-! ## 5. The fit -/

theorem rows_real {R : List KQ} {m : Int} {Tk : List KQ} (h : rowsOk R m Tk = true)
    (hd : (0 : ℝ) < ((nthK R 0).den : ℝ)) (hm : (0 : ℝ) < m) {l : Nat} (hl : l < 20) (f : Fin 4) :
    dot (bT f) (mv (rotM R) (dodCert.V l) + tv Tk) ≤ (nthK c0 0).val := by
  set x := mv (rotM R) (dodCert.V l) + tv Tk with hx
  set S : ℝ := 4 * ((nthK R 0).den : ℝ) * m * D with hS
  have hSp : 0 < S := by have := D_pos; positivity
  have hX : ∀ i : Fin 3, (XT R m Tk l i.val).toR = S * x i := fun i => XT_toR R m Tk hl i hd
  have key : ∀ b0 b1 b2 : Int, [b0, b1, b2] ∈ BV → (b0 : ℝ) * x 0 + b1 * x 1 + b2 * x 2 ≤ (nthK c0 0).val := by
    intro b0 b1 b2 hb
    simp only [rowsOk, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
    have h1 := T.nonneg_of_sgn (h l hl _ hb)
    simp only [T.toR_sub, T.toR_smul, bdot, T.toR_add, List.getD_cons_zero, List.getD_cons_succ] at h1
    have x0 := hX 0; have x1 := hX 1; have x2 := hX 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at x0 x1 x2
    rw [x0, x1, x2] at h1
    have hc : (nthK c0 0).val = (nthK c0 0).num.toR / D := by
      simp only [KQ.val, c0_den, D]; push_cast; rfl
    rw [hc, le_div_iff₀ D_pos]
    have : S * ((b0 : ℝ) * x 0 + b1 * x 1 + b2 * x 2) ≤ 4 * ((nthK R 0).den : ℝ) * m * (nthK c0 0).num.toR := by
      push_cast at h1; nlinarith
    rw [hS] at this
    have h4 : (0 : ℝ) < 4 * ((nthK R 0).den : ℝ) * m := by positivity
    nlinarith
  fin_cases f
  · have := key (-1) (-1) (-1) (by simp [BV]); simp only [dot, bT, Fin.sum_univ_three]; simp at this ⊢; linarith
  · have := key (-1) 1 1 (by simp [BV]); simp only [dot, bT, Fin.sum_univ_three]; simp at this ⊢; linarith
  · have := key 1 (-1) 1 (by simp [BV]); simp only [dot, bT, Fin.sum_univ_three]; simp at this ⊢; linarith
  · have := key 1 1 (-1) (by simp [BV]); simp only [dot, bT, Fin.sum_univ_three]; simp at this ⊢; linarith

/-- The real normal. -/
def nvec : E3 := WithLp.toLp 2 (fun i : Fin 3 => (nT i.val).toR)

theorem ndot_toR {X : Nat → T} {S : ℝ} {x : E3} (hX : ∀ i : Fin 3, (X i.val).toR = S * x i) :
    (ndot X).toR = S * dot nvec x := by
  have x0 := hX 0; have x1 := hX 1; have x2 := hX 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at x0 x1 x2
  simp only [ndot, T.toR_add, T.toR_mul, x0, x1, x2, dot, nvec, Fin.sum_univ_three, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  ring

/-- The scale of both pieces, `480 · D`. -/
def S0 : ℝ := 480 * D

theorem X0_toR {l : Nat} (hl : l < 20) (i : Fin 3) :
    (X0 l i.val).toR = S0 * (mv (rotM R0) (dodCert.V l) + tv T0) i := by
  rw [X0, XT_toR R0 2 T0 hl i (by rw [dens.1]; norm_num), dens.1, S0]; push_cast; ring

theorem X1_toR {l : Nat} (hl : l < 20) (i : Fin 3) :
    (X1 l i.val).toR = S0 * (mv (rotM R1) (dodCert.V l) + tv T1) i := by
  rw [X1, XT_toR R1 1 T1 hl i (by rw [dens.2]; norm_num), dens.2, S0]; push_cast; ring

theorem S0_pos : 0 < S0 := by have := D_pos; unfold S0; positivity

/-- **The upper bound at `2√2 · c₀`.** -/
theorem upper_fitX : Fits dod tet 2 (2 * √2 * (nthK c0 0).val) := by
  obtain ⟨o0, o1, -, -⟩ := rot_orth
  obtain ⟨d0, d1⟩ := det_ok
  have hS0 := rotM_SO o0 d0 (by rw [dens.1]; norm_num)
  have hS1 := rotM_SO o1 d1 (by rw [dens.2]; norm_num)
  have hσ : √2 / 4 * (2 * √2 * (nthK c0 0).val) = (nthK c0 0).val := by
    have : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    linear_combination ((nthK c0 0).val / 2) * this
  have hp := plane_ok
  simp only [planeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hp
  obtain ⟨⟨hnz, hlo⟩, hhi⟩ := hp
  refine TetReduction.tet_upper_s (K := dod) (KV := dodV) (V := dodCert.V) (nv := 20) rfl hS1 hS0
    (T₁ := tv T1) (T₂ := tv T0) (n := nvec) (h := (ndot (X0 3)).toR / S0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- n ≠ 0
    intro hz
    obtain ⟨e, he, hse⟩ := List.any_eq_true.1 hnz
    simp only [bne_iff_ne, ne_eq] at hse
    have c0 := congrArg (fun v : E3 => v 0) hz
    have c1 := congrArg (fun v : E3 => v 1) hz
    have c2 := congrArg (fun v : E3 => v 2) hz
    simp only [nvec, PiLp.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two] at c0 c1 c2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have hs : ∀ x : T, x.toR = 0 → x.sgn = 0 := by
      intro x hx
      rcases T.sgn_spec x with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨_, h'⟩
      · rw [hx] at h'; exact absurd h' (lt_irrefl 0)
      · exact h'
      · rw [hx] at h'; exact absurd h' (lt_irrefl 0)
    rcases he with rfl | rfl | rfl
    · exact hse (hs _ c0)
    · exact hse (hs _ c1)
    · exact hse (hs _ c2)
  · have := c0_pos; positivity
  · rintro x hx
    rw [← dod_Vs] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l, by have e : dodCert.verts.length = 20 := rfl; omega, rfl⟩
  · intro l hl f
    rw [hσ]; exact rows_real rows1 (by rw [dens.2]; norm_num) (by norm_num) hl f
  · intro l hl f
    rw [hσ]; exact rows_real rows0 (by rw [dens.1]; norm_num) (by norm_num) hl f
  · intro l hl
    have h1 := T.nonneg_of_sgn (hlo l hl)
    rw [T.toR_sub, ndot_toR (X0_toR (by norm_num)), ndot_toR (X1_toR hl)] at h1
    rw [ndot_toR (X0_toR (by norm_num)), mul_div_cancel_left₀ _ S0_pos.ne']
    have := S0_pos
    nlinarith
  · intro l hl
    have h1 := T.nonneg_of_sgn (hhi l hl)
    rw [T.toR_sub, ndot_toR (X0_toR hl), ndot_toR (X0_toR (by norm_num))] at h1
    rw [ndot_toR (X0_toR (by norm_num)), mul_div_cancel_left₀ _ S0_pos.ne']
    have := S0_pos
    nlinarith

/-- `dodintet_s0` of `SpecEq` is the `s₀` of `KChecks`. -/
theorem s0_eq : dodintet_s0 = s0expr := rfl

/-- **Two unit-edge dodecahedra fit in the tetrahedron of edge `s₀`.** -/
theorem upper_fit_s0 : Fits dod tet 2 dodintet_s0 := by
  rw [s0_eq, s0expr_eq]; exact upper_fitX

end

end PackLean.A9q.Upper

#assert_std_axioms PackLean.A9q.Upper.upper_fitX PackLean.A9q.Upper.upper_fit_s0
  PackLean.A9q.Upper.rotM_SO
