import PackLean.A9q.TowerSem
import PackLean.Formal.DTLocalBox
import PackLean.AxiomAudit

/-!
# A9q stage 4: the value of the candidate polynomial `candPolyX` (way X)

Design: `plan/A9q_dodintet_eq_design.md` §10.  The tower form of `Formal/DTLocalVal.lean` (A9k 7c-3, way Y):
the coefficients are tower integers (`TowerSem.TS`), the base point and direction of the tube and the centre
quaternion are in K, the side direction `w` is rational, and `c̄`, `k̂` are the exact `c₀`, `k` over `Dc`.

At `x = (u, w, p₁, p₂, p₃)`:
* `n·dl = (p0 + u·d + w·ŵ, dl)` (`nIP_val`), i.e. `dl · (tXx, tYx, 1)`;
* `q = q_c ⊗ (1, p)` (`Q_val`, `qcX`), its rotation entries `Rq(q)` and `|q|²` (`mkM_val`);
* **`cand_valX`**: if `R` is the rotation of `qcX t p` (`QRotT`), then `candPolyX (locPartsX P t) cd` has the value
  `4·Dc·dl·dv·|q|²·(dualX(n, R) − κ_t(n))`.
-/

namespace PackLean.A9q.LocalXVal

open PackLean.D28 (FE Mono Poly padd psum psmulZ incAt nth fIsZero)
open PackLean.D45DT (BV BTOP)
open PackLean.A9q.LocalX
open PackLean.A9q.TowerSem (tv G8 TS tv_tI g8_tI tv_tz)
open PackLean.A9q.PolySemT (pEvalN WFN padd_WF pEvalN_padd psmulZ_WF pEvalN_psmulZ psum_WF pEvalN_psum pmul_spec
  psmulF_WF pEvalN_psmulF WFN_cons WFN_nil pEvalN_cons pEvalN_nil)
open PackLean.Formal.PolySemN (monoN_replicate monoN_incAt incAt_length)
open PackLean.Formal.BoxTree (monoN)
open PackLean.Formal PackLean.Formal.PolyLP
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.DTLocalBox (QRotT)
open PackLean.Formal.TetintLocalForm (qmulR)
open scoped Matrix

noncomputable section

/-! ## 1. Values with the invariant -/

/-- `p` has the invariant `WFN 5 TS` and the value `v` at `x`. -/
def PVN (x : Fin 5 → ℝ) (p : Poly) (v : ℝ) : Prop := WFN 5 TS p ∧ pEvalN 5 TS p x = v

variable {x : Fin 5 → ℝ}

theorem PVN.congr {p : Poly} {a b : ℝ} (h : PVN x p a) (e : a = b) : PVN x p b := e ▸ h

theorem PVN.add {p q : Poly} {a b : ℝ} (hp : PVN x p a) (hq : PVN x q b) :
    PVN x (padd p q) (a + b) :=
  ⟨padd_WF hp.1 hq.1, by rw [pEvalN_padd x hp.1 hq.1, hp.2, hq.2]⟩

theorem PVN.smul (c : ℤ) {p : Poly} {a : ℝ} (hp : PVN x p a) : PVN x (psmulZ c p) (c * a) :=
  ⟨psmulZ_WF c hp.1, by rw [pEvalN_psmulZ x c p, hp.2]⟩

theorem PVN.sub {p q : Poly} {a b : ℝ} (hp : PVN x p a) (hq : PVN x q b) : PVN x (pS p q) (a - b) :=
  (hp.add (hq.smul (-1))).congr (by push_cast; ring)

theorem PVN.mul {p q : Poly} {a b : ℝ} (hp : PVN x p a) (hq : PVN x q b) : PVN x (pM p q) (a * b) :=
  have h := pmul_spec (S := TS) x hp.1 hq.1
  ⟨h.1, by rw [show pM p q = PolySemT.pmulS TS p q from rfl, h.2, hp.2, hq.2]⟩

theorem PVN.smulT {c : FE} (hc : G8 c) {p : Poly} {a : ℝ} (hp : PVN x p a) :
    PVN x (psmulT c p) (tv c * a) :=
  ⟨psmulF_WF (S := TS) hc hp.1, by
    rw [show psmulT c p = PolySemT.psmulS TS c p from rfl, pEvalN_psmulF (S := TS) x hc hp.1, hp.2]; rfl⟩

theorem PVN.nil : PVN x [] 0 := ⟨WFN_nil, rfl⟩

theorem PVN.psum3 {p0 p1 p2 : Poly} {a b c : ℝ} (h0 : PVN x p0 a) (h1 : PVN x p1 b)
    (h2 : PVN x p2 c) : PVN x (psum [p0, p1, p2]) (a + b + c) :=
  (((PVN.nil.add h0).add h1).add h2).congr (by ring)

theorem mono_zero5 : monoN 5 M5 x = 1 := by
  have h : M5 = List.replicate 5 0 := rfl
  rw [h]; exact monoN_replicate x

theorem tv_of_isZero {c : FE} (h : fIsZero c = true) : tv c = 0 := by
  have hz : ∀ i, nth c i 0 = 0 := by
    intro i
    unfold fIsZero at h
    unfold nth
    by_cases hi : i < c.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 h _ (List.getElem_mem hi)
      simpa using this
    · exact List.getD_eq_default _ _ (by omega)
  simp only [tv, toT, hz]
  have : (⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩ : PackLean.A9q.Tower.T) = toT tz := rfl
  rw [this]; exact tv_tz

theorem PVN.I (c : ℤ) : PVN x (pI c) c := by
  unfold pI
  split_ifs with h
  · have : c = 0 := beq_iff_eq.1 h
    subst this; exact PVN.nil.congr (by simp)
  · refine ⟨WFN_cons.2 ⟨⟨rfl, g8_tI c⟩, WFN_nil⟩, ?_⟩
    rw [pEvalN_cons, pEvalN_nil]
    show tv (tI c) * monoN 5 M5 x + 0 = c
    rw [tv_tI, mono_zero5]; ring

theorem PVN.F {c : FE} (hc : G8 c) : PVN x (pF c) (tv c) := by
  unfold pF
  split_ifs with h
  · exact PVN.nil.congr (tv_of_isZero h).symm
  · refine ⟨WFN_cons.2 ⟨⟨rfl, hc⟩, WFN_nil⟩, ?_⟩
    rw [pEvalN_cons, pEvalN_nil]
    show tv c * monoN 5 M5 x + 0 = tv c
    rw [mono_zero5]; ring

theorem PVN.V (i : ℕ) (hi : i < 5) {c : FE} (hc : G8 c) : PVN x (pV i c) (tv c * x ⟨i, hi⟩) := by
  unfold pV
  split_ifs with h
  · exact PVN.nil.congr (by rw [tv_of_isZero h]; ring)
  · have hm : M5.length = 5 := rfl
    refine ⟨WFN_cons.2 ⟨⟨(incAt_length _ _).trans hm, hc⟩, WFN_nil⟩, ?_⟩
    rw [pEvalN_cons, pEvalN_nil]
    show tv c * monoN 5 (incAt M5 i) x + 0 = _
    rw [monoN_incAt hm i hi x, mono_zero5]; ring

/-! ## 2. The parts of `locPartsX` as named polynomials (`locPartsX_eq` is `rfl`) -/

def qcP (t : TubeX) : List Poly := t.q.map pF
def pqP : List Poly := [pI 1, pV 2 (tI 1), pV 3 (tI 1), pV 4 (tI 1)]

def qmW (w1 x1 y1 z1 w2 x2 y2 z2 : Poly) : Poly := pS (pS (pS (pM w1 w2) (pM x1 x2)) (pM y1 y2)) (pM z1 z2)
def qmA (w1 x1 y1 z1 w2 x2 y2 z2 : Poly) : Poly := pS (padd (padd (pM w1 x2) (pM x1 w2)) (pM y1 z2)) (pM z1 y2)
def qmB (w1 x1 y1 z1 w2 x2 y2 z2 : Poly) : Poly := padd (padd (pS (pM w1 y2) (pM x1 z2)) (pM y1 w2)) (pM z1 x2)
def qmC (w1 x1 y1 z1 w2 x2 y2 z2 : Poly) : Poly := padd (pS (padd (pM w1 z2) (pM x1 y2)) (pM y1 x2)) (pM z1 w2)

def QW (t : TubeX) : Poly := qmW (nth (qcP t) 0 []) (nth (qcP t) 1 []) (nth (qcP t) 2 []) (nth (qcP t) 3 [])
  (nth pqP 0 []) (nth pqP 1 []) (nth pqP 2 []) (nth pqP 3 [])
def QA (t : TubeX) : Poly := qmA (nth (qcP t) 0 []) (nth (qcP t) 1 []) (nth (qcP t) 2 []) (nth (qcP t) 3 [])
  (nth pqP 0 []) (nth pqP 1 []) (nth pqP 2 []) (nth pqP 3 [])
def QB (t : TubeX) : Poly := qmB (nth (qcP t) 0 []) (nth (qcP t) 1 []) (nth (qcP t) 2 []) (nth (qcP t) 3 [])
  (nth pqP 0 []) (nth pqP 1 []) (nth pqP 2 []) (nth pqP 3 [])
def QC (t : TubeX) : Poly := qmC (nth (qcP t) 0 []) (nth (qcP t) 1 []) (nth (qcP t) 2 []) (nth (qcP t) 3 [])
  (nth pqP 0 []) (nth pqP 1 []) (nth pqP 2 []) (nth pqP 3 [])

def mkM (w a b c : Poly) : List Poly :=
  [pS (pS (padd (pM w w) (pM a a)) (pM b b)) (pM c c), psmulZ 2 (pS (pM a b) (pM w c)),
   psmulZ 2 (padd (pM a c) (pM w b)),
   psmulZ 2 (padd (pM a b) (pM w c)), pS (padd (pS (pM w w) (pM a a)) (pM b b)) (pM c c),
   psmulZ 2 (pS (pM b c) (pM w a)),
   psmulZ 2 (pS (pM a c) (pM w b)), psmulZ 2 (padd (pM b c) (pM w a)),
   pS (pS (padd (pM w w) (pM c c)) (pM a a)) (pM b b)]
def mkN (w a b c : Poly) : Poly := padd (padd (pM w w) (pM a a)) (padd (pM b b) (pM c c))

def MP (t : TubeX) : List Poly := mkM (QW t) (QA t) (QB t) (QC t)
def NqP (t : TubeX) : Poly := mkN (QW t) (QA t) (QB t) (QC t)

def nIP (t : TubeX) : List Poly :=
  [padd (padd (pF (nth t.p0 0 tz)) (pV 0 (nth t.d 0 tz))) (pV 1 (tI (nth t.w 0 0))),
   padd (padd (pF (nth t.p0 1 tz)) (pV 0 (nth t.d 1 tz))) (pV 1 (tI (nth t.w 1 0))),
   pI t.dl]

def XP (P : PrmX) (t : TubeX) (v : ℕ) : List Poly := (List.range 3).map (fun i =>
  pSum ((List.range 3).map (fun j => psmulT ((nth P.verts v []).getD j tz) (nth (MP t) (3 * i + j) []))))

def ntP (t : TubeX) (Xv : List Poly) : Poly :=
  psmulZ (4 * (Dc : Int)) (pSum ((List.range 3).map (fun i => pM (nth (nIP t) i []) (nth Xv i []))))

def wtsP (t : TubeX) (f : ℕ) : Poly :=
  pSum ((List.range 3).map (fun i => psmulZ (nth (nth BV BTOP []) i 0 - nth (nth BV f []) i 0) (nth (nIP t) i [])))

def btP (t : TubeX) (f : ℕ) (Xv : List Poly) : Poly :=
  psmulZ (Dc : Int) (pM (wtsP t f) (pSum ((List.range 3).map (fun i => psmulZ (nth (nth BV f []) i 0) (nth Xv i [])))))

def subP (P : PrmX) (t : TubeX) : Poly :=
  psmulZ (4 * (P.dv : Int))
    (pM (padd (psmulT c0n (pSum ((List.range 3).map (fun i => psmulZ (nth (nth BV BTOP []) i 0) (nth (nIP t) i [])))))
              (pSum ((List.range 3).map (fun i => psmulT (nth (kapX t.side) i tz) (nth (nIP t) i [])))))
        (NqP t))

theorem locPartsX_eq (P : PrmX) (t : TubeX) : locPartsX P t =
    { nterm := ((List.range P.verts.length).map (XP P t)).map (ntP t)
      bterm := (List.range 4).map (fun f => ((List.range P.verts.length).map (XP P t)).map (btP t f))
      sub := subP P t } := rfl

/-! ## 3. The values of the parts -/

theorem range3 : List.range 3 = [0, 1, 2] := rfl

theorem pF_tz : pF tz = [] := by decide

/-- The real components of the centre quaternion. -/
def qa (t : TubeX) (i : ℕ) : ℝ := tv (nth t.q i tz)

/-- `q_c ⊗ (1, p)`. -/
def qcX (t : TubeX) (p1 p2 p3 : ℝ) : ℝ × ℝ × ℝ × ℝ := qmulR (qa t 0) (qa t 1) (qa t 2) (qa t 3) 1 p1 p2 p3

theorem nth_qcP (t : TubeX) (i : ℕ) : nth (qcP t) i [] = pF (nth t.q i tz) := by
  unfold qcP nth
  rw [← pF_tz, List.getD_map]

theorem qm_val {w1 x1 y1 z1 w2 x2 y2 z2 : Poly} {W1 X1 Y1 Z1 W2 X2 Y2 Z2 : ℝ}
    (h1 : PVN x w1 W1) (h2 : PVN x x1 X1) (h3 : PVN x y1 Y1) (h4 : PVN x z1 Z1)
    (h5 : PVN x w2 W2) (h6 : PVN x x2 X2) (h7 : PVN x y2 Y2) (h8 : PVN x z2 Z2) :
    PVN x (qmW w1 x1 y1 z1 w2 x2 y2 z2) (qmulR W1 X1 Y1 Z1 W2 X2 Y2 Z2).1 ∧
    PVN x (qmA w1 x1 y1 z1 w2 x2 y2 z2) (qmulR W1 X1 Y1 Z1 W2 X2 Y2 Z2).2.1 ∧
    PVN x (qmB w1 x1 y1 z1 w2 x2 y2 z2) (qmulR W1 X1 Y1 Z1 W2 X2 Y2 Z2).2.2.1 ∧
    PVN x (qmC w1 x1 y1 z1 w2 x2 y2 z2) (qmulR W1 X1 Y1 Z1 W2 X2 Y2 Z2).2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((((h1.mul h5).sub (h2.mul h6)).sub (h3.mul h7)).sub (h4.mul h8)).congr (by simp only [qmulR])
  · exact ((((h1.mul h6).add (h2.mul h5)).add (h3.mul h8)).sub (h4.mul h7)).congr (by simp only [qmulR])
  · exact ((((h1.mul h7).sub (h2.mul h8)).add (h3.mul h5)).add (h4.mul h6)).congr (by simp only [qmulR])
  · exact ((((h1.mul h8).add (h2.mul h7)).sub (h3.mul h6)).add (h4.mul h5)).congr (by simp only [qmulR])

/-- **The quaternion `q_c ⊗ (1, p)`** at `x`. -/
theorem Q_val (t : TubeX) (hq : ∀ i, G8 (nth t.q i tz)) :
    PVN x (QW t) (qcX t (x 2) (x 3) (x 4)).1 ∧ PVN x (QA t) (qcX t (x 2) (x 3) (x 4)).2.1 ∧
    PVN x (QB t) (qcX t (x 2) (x 3) (x 4)).2.2.1 ∧ PVN x (QC t) (qcX t (x 2) (x 3) (x 4)).2.2.2 := by
  have c : ∀ i, PVN x (nth (qcP t) i []) (qa t i) := fun i => by
    rw [nth_qcP]; exact PVN.F (hq i)
  have e0 : PVN x (nth pqP 0 []) 1 := (PVN.I (x := x) 1).congr (by norm_num)
  have e1 : PVN x (nth pqP 1 []) (x 2) := (PVN.V 2 (by norm_num) (g8_tI 1)).congr (by rw [tv_tI]; simp)
  have e2 : PVN x (nth pqP 2 []) (x 3) := (PVN.V 3 (by norm_num) (g8_tI 1)).congr (by rw [tv_tI]; simp)
  have e3 : PVN x (nth pqP 3 []) (x 4) := (PVN.V 4 (by norm_num) (g8_tI 1)).congr (by rw [tv_tI]; simp)
  exact qm_val (c 0) (c 1) (c 2) (c 3) e0 e1 e2 e3

theorem mkM_val {w a b c : Poly} {W A B C : ℝ} (hw : PVN x w W) (ha : PVN x a A) (hb : PVN x b B)
    (hc : PVN x c C) :
    (∀ k < 9, PVN x (nth (mkM w a b c) k []) (nth (QuadSem.rqList W A B C) k 0)) ∧
    PVN x (mkN w a b c) (W ^ 2 + A ^ 2 + B ^ 2 + C ^ 2) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · interval_cases k <;> simp only [mkM, nth, List.getD_cons_zero, List.getD_cons_succ, QuadSem.rqList]
    · exact ((((hw.mul hw).add (ha.mul ha)).sub (hb.mul hb)).sub (hc.mul hc)).congr (by ring)
    · exact (((ha.mul hb).sub (hw.mul hc)).smul 2).congr (by push_cast; ring)
    · exact (((ha.mul hc).add (hw.mul hb)).smul 2).congr (by push_cast; ring)
    · exact (((ha.mul hb).add (hw.mul hc)).smul 2).congr (by push_cast; ring)
    · exact ((((hw.mul hw).sub (ha.mul ha)).add (hb.mul hb)).sub (hc.mul hc)).congr (by ring)
    · exact (((hb.mul hc).sub (hw.mul ha)).smul 2).congr (by push_cast; ring)
    · exact (((ha.mul hc).sub (hw.mul hb)).smul 2).congr (by push_cast; ring)
    · exact (((hb.mul hc).add (hw.mul ha)).smul 2).congr (by push_cast; ring)
    · exact ((((hw.mul hw).add (hc.mul hc)).sub (ha.mul ha)).sub (hb.mul hb)).congr (by ring)
  · exact (((hw.mul hw).add (ha.mul ha)).add ((hb.mul hb).add (hc.mul hc))).congr (by ring)

/-- The point of the tube in the chart: `dl·(X, Y) = p0 + u·d + w·ŵ`. -/
def tXx (t : TubeX) (u w : ℝ) : ℝ := (tv (nth t.p0 0 tz) + u * tv (nth t.d 0 tz) + w * (nth t.w 0 0 : ℤ)) / t.dl
def tYx (t : TubeX) (u w : ℝ) : ℝ := (tv (nth t.p0 1 tz) + u * tv (nth t.d 1 tz) + w * (nth t.w 1 0 : ℤ)) / t.dl

/-- The value of `n·dl` by coordinate. -/
def nIv (t : TubeX) (x : Fin 5 → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then t.dl * tXx t (x 0) (x 1) else if i = 1 then t.dl * tYx t (x 0) (x 1) else t.dl

/-- The conditions of a tube used by the values (all coordinates are tower integers of length 8). -/
def tubeG (t : TubeX) : Prop :=
  0 < t.dl ∧ (∀ i, G8 (nth t.p0 i tz)) ∧ (∀ i, G8 (nth t.d i tz)) ∧ (∀ i, G8 (nth t.q i tz))

theorem nIP_val {t : TubeX} (ht : tubeG t) : ∀ i < 3, PVN x (nth (nIP t) i []) (nIv t x i) := by
  obtain ⟨hdl, hp, hd, _⟩ := ht
  have hd' : (t.dl : ℝ) ≠ 0 := by exact_mod_cast hdl.ne'
  intro i hi
  interval_cases i <;> simp only [nIP, nth, List.getD_cons_zero, List.getD_cons_succ]
  · refine (((PVN.F (hp 0)).add (PVN.V 0 (by norm_num) (hd 0))).add (PVN.V 1 (by norm_num) (g8_tI _))).congr ?_
    simp only [nIv, ite_true, tXx, tv_tI]
    have e0 : x ⟨0, by norm_num⟩ = x 0 := rfl
    have e1 : x ⟨1, by norm_num⟩ = x 1 := rfl
    rw [e0, e1]; simp only [nth]; field_simp
  · refine (((PVN.F (hp 1)).add (PVN.V 0 (by norm_num) (hd 1))).add (PVN.V 1 (by norm_num) (g8_tI _))).congr ?_
    simp only [nIv, one_ne_zero, ite_false, ite_true, tYx, tv_tI]
    have e0 : x ⟨0, by norm_num⟩ = x 0 := rfl
    have e1 : x ⟨1, by norm_num⟩ = x 1 := rfl
    rw [e0, e1]; simp only [nth]; field_simp
  · exact (PVN.I _).congr (by simp [nIv])

/-- The vertex entries are good. -/
def vertsG (P : PrmX) : Prop := ∀ v j, G8 ((nth P.verts v []).getD j tz)

/-- `X_v` with the rotation entries `m`. -/
def Xr (P : PrmX) (m : ℕ → ℝ) (v i : ℕ) : ℝ :=
  tv ((nth P.verts v []).getD 0 tz) * m (3 * i) + tv ((nth P.verts v []).getD 1 tz) * m (3 * i + 1)
    + tv ((nth P.verts v []).getD 2 tz) * m (3 * i + 2)

theorem XP_val (P : PrmX) (t : TubeX) (v : ℕ) (hV : vertsG P)
    {m : ℕ → ℝ} (hM : ∀ k < 9, PVN x (nth (MP t) k []) (m k)) :
    ∀ i < 3, PVN x (nth (XP P t v) i []) (Xr P m v i) := by
  intro i hi
  have e : nth (XP P t v) i [] = pSum ((List.range 3).map (fun j =>
      psmulT ((nth P.verts v []).getD j tz) (nth (MP t) (3 * i + j) []))) := by
    unfold XP nth
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [e, pSum, range3]
  simp only [List.map_cons, List.map_nil]
  exact (PVN.psum3 ((hM _ (by omega)).smulT (hV v 0)) ((hM _ (by omega)).smulT (hV v 1))
    ((hM _ (by omega)).smulT (hV v 2))).congr (by simp [Xr])

def s3 (g : ℕ → ℝ) : ℝ := g 0 + g 1 + g 2

theorem ntP_val {t : TubeX} (ht : tubeG t) {Xv : List Poly} {Xs : ℕ → ℝ}
    (hX : ∀ i < 3, PVN x (nth Xv i []) (Xs i)) :
    PVN x (ntP t Xv) (((4 * (Dc : ℤ) : ℤ) : ℝ) * s3 (fun i => nIv t x i * Xs i)) := by
  have hn := nIP_val (x := x) ht
  unfold ntP
  rw [pSum, range3]
  simp only [List.map_cons, List.map_nil]
  exact ((PVN.psum3 ((hn 0 (by norm_num)).mul (hX 0 (by norm_num))) ((hn 1 (by norm_num)).mul (hX 1 (by norm_num)))
    ((hn 2 (by norm_num)).mul (hX 2 (by norm_num)))).smul _).congr (by simp only [s3])

def wv (t : TubeX) (x : Fin 5 → ℝ) (f : ℕ) : ℝ :=
  s3 (fun i => ((nth (nth BV BTOP []) i 0 - nth (nth BV f []) i 0 : ℤ) : ℝ) * nIv t x i)

theorem wtsP_val {t : TubeX} (ht : tubeG t) (f : ℕ) : PVN x (wtsP t f) (wv t x f) := by
  have hn := nIP_val (x := x) ht
  unfold wtsP
  rw [pSum, range3]
  simp only [List.map_cons, List.map_nil]
  exact (PVN.psum3 ((hn 0 (by norm_num)).smul _) ((hn 1 (by norm_num)).smul _)
    ((hn 2 (by norm_num)).smul _)).congr (by simp only [wv, s3])

def bE (t : TubeX) (x : Fin 5 → ℝ) (Xs : ℕ → ℝ) (f : ℕ) : ℝ :=
  ((Dc : ℤ) : ℝ) * (wv t x f * s3 (fun i => ((nth (nth BV f []) i 0 : ℤ) : ℝ) * Xs i))

theorem btP_val {t : TubeX} (ht : tubeG t) (f : ℕ) {Xv : List Poly} {Xs : ℕ → ℝ}
    (hX : ∀ i < 3, PVN x (nth Xv i []) (Xs i)) : PVN x (btP t f Xv) (bE t x Xs f) := by
  unfold btP
  rw [pSum, range3]
  simp only [List.map_cons, List.map_nil]
  exact (((wtsP_val ht f).mul (PVN.psum3 ((hX 0 (by norm_num)).smul _) ((hX 1 (by norm_num)).smul _)
    ((hX 2 (by norm_num)).smul _))).smul _).congr (by simp only [bE, s3])

/-- The constants are good. -/
def constG (side : ℕ) : Prop := G8 c0n ∧ ∀ i, G8 (nth (kapX side) i tz)

def sE (P : PrmX) (t : TubeX) (x : Fin 5 → ℝ) (Nqv : ℝ) : ℝ :=
  (((4 * (P.dv : ℤ)) : ℤ) : ℝ) *
    ((tv c0n * s3 (fun i => ((nth (nth BV BTOP []) i 0 : ℤ) : ℝ) * nIv t x i)
      + s3 (fun i => tv (nth (kapX t.side) i tz) * nIv t x i)) * Nqv)

theorem subP_val (P : PrmX) {t : TubeX} (ht : tubeG t) (hk : constG t.side) {Nqv : ℝ} (hN : PVN x (NqP t) Nqv) :
    PVN x (subP P t) (sE P t x Nqv) := by
  have hn := nIP_val (x := x) ht
  unfold subP
  rw [pSum, pSum, range3]
  simp only [List.map_cons, List.map_nil]
  have hA := (PVN.psum3 ((hn 0 (by norm_num)).smul (nth (nth BV BTOP []) 0 0))
    ((hn 1 (by norm_num)).smul (nth (nth BV BTOP []) 1 0)) ((hn 2 (by norm_num)).smul (nth (nth BV BTOP []) 2 0))).smulT
    hk.1
  have hB := PVN.psum3 ((hn 0 (by norm_num)).smulT (hk.2 0)) ((hn 1 (by norm_num)).smulT (hk.2 1))
    ((hn 2 (by norm_num)).smulT (hk.2 2))
  exact (((hA.add hB).mul hN).smul (4 * (P.dv : Int))).congr (by simp only [sE, s3])

/-! ## 4. The candidate polynomial -/

theorem nth_map_range {F : ℕ → List Poly} {n k : ℕ} (hk : k < n) :
    nth ((List.range n).map F) k [] = F k := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem nth_map_map_range {g : ℕ → List Poly} {h : List Poly → Poly} {n k : ℕ} (hk : k < n) :
    nth (((List.range n).map g).map h) k [] = h (g k) := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_map, List.getElem_range]

theorem cand_eq (P : PrmX) (t : TubeX) {cd : List ℕ} (hc : ∀ j < 4, nth cd j 0 < P.verts.length) :
    candPolyX (locPartsX P t) cd = pS (padd (ntP t (XP P t (nth cd 0 0)))
      (psum [btP t 0 (XP P t (nth cd 1 0)), btP t 1 (XP P t (nth cd 2 0)),
        btP t 3 (XP P t (nth cd 3 0))])) (subP P t) := by
  rw [locPartsX_eq]
  simp only [candPolyX, pSum, List.map_cons, List.map_nil]
  rw [nth_map_map_range (hc 0 (by norm_num)), nth_map_range (show 0 < 4 by norm_num),
    nth_map_range (show 1 < 4 by norm_num), nth_map_range (show 3 < 4 by norm_num),
    nth_map_map_range (hc 1 (by norm_num)), nth_map_map_range (hc 2 (by norm_num)),
    nth_map_map_range (hc 3 (by norm_num))]

def candE (P : PrmX) (t : TubeX) (cd : List ℕ) (m : ℕ → ℝ) (Nqv : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  ((4 * (Dc : ℤ) : ℤ) : ℝ) * s3 (fun i => nIv t x i * Xr P m (nth cd 0 0) i)
    + (bE t x (Xr P m (nth cd 1 0)) 0 + bE t x (Xr P m (nth cd 2 0)) 1 + bE t x (Xr P m (nth cd 3 0)) 3)
    - sE P t x Nqv

theorem cand_PV (P : PrmX) {t : TubeX} (hV : vertsG P) (ht : tubeG t) (hk : constG t.side)
    {cd : List ℕ} (hc : ∀ j < 4, nth cd j 0 < P.verts.length) {m : ℕ → ℝ}
    (hM : ∀ k < 9, PVN x (nth (MP t) k []) (m k)) {Nqv : ℝ} (hN : PVN x (NqP t) Nqv) :
    PVN x (candPolyX (locPartsX P t) cd) (candE P t cd m Nqv x) := by
  rw [cand_eq P t hc]
  have hX := fun v => XP_val (x := x) P t v hV hM
  exact ((ntP_val ht (hX _)).add (PVN.psum3 (btP_val ht 0 (hX _)) (btP_val ht 1 (hX _))
    (btP_val ht 3 (hX _)))).sub (subP_val P ht hk hN)

/-! ## 5. The value with a rotation -/

/-- The vertices as real vectors. -/
def VXr (P : PrmX) (v : ℕ) : E3 :=
  WithLp.toLp 2 (fun j => tv ((nth P.verts v []).getD j.val tz) / P.dv)

/-- The constants as real numbers. -/
def c0v : ℝ := tv c0n / (Dc : ℝ)
def kapR (side : ℕ) (X Y : ℝ) : ℝ :=
  (tv (nth (kapX side) 0 tz) * X + tv (nth (kapX side) 1 tz) * Y + tv (nth (kapX side) 2 tz)) / (Dc : ℝ)

/-- The dual bound of way X (as `TetFar.dualB`, with the vertices `VXr` and the scale `c0v`). -/
def dualX (P : PrmX) (p : E3) (R : M3) (v0 : ℕ) (lf : Fin 4 → ℕ) : ℝ :=
  dot p (mv R (VXr P v0)) + 1 / 4 * ∑ f, (dot p (bT 2) - dot p (bT f)) * dot (bT f) (mv R (VXr P (lf f)))
    - c0v * dot p (bT 2)

def pE (t : TubeX) (x : Fin 5 → ℝ) : E3 := !₂[tXx t (x 0) (x 1), tYx t (x 0) (x 1), 1]

def lfOf (cd : List ℕ) : Fin 4 → ℕ := ![nth cd 1 0, nth cd 2 0, nth cd 1 0, nth cd 3 0]

theorem Xr_rot (P : PrmX) (hdv : 0 < P.dv) (R : M3) (Nq : ℝ) (v : ℕ) (i : Fin 3) :
    Xr P (fun k => Nq * OctFar.rN R (k / 3) (k % 3)) v i.val = Nq * P.dv * (mv R (VXr P v)) i := by
  have hd : (P.dv : ℝ) ≠ 0 := by exact_mod_cast hdv.ne'
  fin_cases i <;> simp [Xr, OctFar.rN, mv_apply, Fin.sum_univ_three, VXr] <;> field_simp <;> ring

theorem Dc_pos : 0 < Dc := by decide

theorem cand_val_eq (P : PrmX) (t : TubeX) (hdv : 0 < P.dv) (cd : List ℕ) (R : M3) (Nq : ℝ) (x : Fin 5 → ℝ) :
    candE P t cd (fun k => Nq * OctFar.rN R (k / 3) (k % 3)) Nq x
      = 4 * Dc * t.dl * P.dv * Nq *
        (dualX P (pE t x) R (nth cd 0 0) (lfOf cd) - kapR t.side (tXx t (x 0) (x 1)) (tYx t (x 0) (x 1))) := by
  have hDc : ((Dc : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Dc_pos.ne'
  have r0 : ∀ v, Xr P (fun k => Nq * OctFar.rN R (k / 3) (k % 3)) v 0
      = Nq * P.dv * (mv R (VXr P v)) 0 := fun v => Xr_rot P hdv R Nq v 0
  have r1 : ∀ v, Xr P (fun k => Nq * OctFar.rN R (k / 3) (k % 3)) v 1
      = Nq * P.dv * (mv R (VXr P v)) 1 := fun v => Xr_rot P hdv R Nq v 1
  have r2 : ∀ v, Xr P (fun k => Nq * OctFar.rN R (k / 3) (k % 3)) v 2
      = Nq * P.dv * (mv R (VXr P v)) 2 := fun v => Xr_rot P hdv R Nq v 2
  simp only [candE, bE, sE, wv, s3, r0, r1, r2]
  simp [nIv, BV, BTOP, nth, dualX, dot, Fin.sum_univ_three, Fin.sum_univ_four, c0v, kapR, lfOf, pE, bT, -mv_apply]
  field_simp
  ring

/-- **The value of the candidate polynomial.** -/
theorem cand_valX {P : PrmX} {t : TubeX} (hdv : 0 < P.dv) (hV : vertsG P) (ht : tubeG t) (hk : constG t.side)
    {cd : List ℕ} (hc : ∀ j < 4, nth cd j 0 < P.verts.length) (x : Fin 5 → ℝ) {R : M3}
    (hR : QRotT R (qcX t (x 2) (x 3) (x 4))) :
    WFN 5 TS (candPolyX (locPartsX P t) cd) ∧
    pEvalN 5 TS (candPolyX (locPartsX P t) cd) x
      = 4 * Dc * t.dl * P.dv *
        ((qcX t (x 2) (x 3) (x 4)).1 ^ 2 + (qcX t (x 2) (x 3) (x 4)).2.1 ^ 2
          + (qcX t (x 2) (x 3) (x 4)).2.2.1 ^ 2 + (qcX t (x 2) (x 3) (x 4)).2.2.2 ^ 2) *
        (dualX P (pE t x) R (nth cd 0 0) (lfOf cd) - kapR t.side (tXx t (x 0) (x 1)) (tYx t (x 0) (x 1))) := by
  obtain ⟨q0, q1, q2, q3⟩ := Q_val (x := x) t ht.2.2.2
  obtain ⟨hM, hN⟩ := mkM_val q0 q1 q2 q3
  have hM' : ∀ k < 9, PVN x (nth (MP t) k [])
      ((fun k => ((qcX t (x 2) (x 3) (x 4)).1 ^ 2 + (qcX t (x 2) (x 3) (x 4)).2.1 ^ 2
          + (qcX t (x 2) (x 3) (x 4)).2.2.1 ^ 2 + (qcX t (x 2) (x 3) (x 4)).2.2.2 ^ 2)
        * OctFar.rN R (k / 3) (k % 3)) k) :=
    fun k hk => (hM k hk).congr (hR.2 k hk)
  have h := cand_PV P hV ht hk hc hM' hN
  exact ⟨h.1, h.2.trans (cand_val_eq P t hdv cd R _ x)⟩

/-- The invariant of the candidate polynomial (for `splitE0`). -/
theorem cand_WF {P : PrmX} {t : TubeX} (hV : vertsG P) (ht : tubeG t) (hk : constG t.side)
    {cd : List ℕ} (hc : ∀ j < 4, nth cd j 0 < P.verts.length) : WFN 5 TS (candPolyX (locPartsX P t) cd) := by
  obtain ⟨q0, q1, q2, q3⟩ := Q_val (x := (0 : Fin 5 → ℝ)) t ht.2.2.2
  obtain ⟨hM, hN⟩ := mkM_val q0 q1 q2 q3
  exact (cand_PV P hV ht hk hc hM hN).1

#assert_std_axioms PackLean.A9q.LocalXVal.cand_valX PackLean.A9q.LocalXVal.cand_WF

end

end PackLean.A9q.LocalXVal
