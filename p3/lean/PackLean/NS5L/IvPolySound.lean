import PackLean.NS5L.IvPoly
import PackLean.NS5L.FaceSound

/-!
# NS5L 段 5：`IvPoly` の健全性（2026-12-05）

設計 `plan/NS5L_design.md` 18.3 節の部品 2。実数の多項式 `polyR xs cs = Σ cf·x^e`（`cs` は指数と実数の係数の並び）
について、箱 `BoxMem D xs B`（`D·xⱼ ∈ B[j]`）と係数の区間（`C·cf ∈ c`）から
`C·D^dm·polyR xs cs ∈ polyIv B D dm ts`（`polyIv_mem`）。整数係数の多項式の値の区間の検査 `coefOk` の意味
（`coefOk_sound`：`C·polyR ∈ I`）。
-/

namespace PackLean.NS5L

open PackLean.NS5L.Core

noncomputable section

/-- 単項式の値 `Π xⱼ^{eⱼ}`（短い方の長さまで）。 -/
def monoR : List ℝ → List ℕ → ℝ
  | x :: xs, e :: es => x ^ e * monoR xs es
  | _, _ => 1

/-- 多項式の値 `Σ cf·x^e`。 -/
def polyR (xs : List ℝ) : List (List ℕ × ℝ) → ℝ
  | [] => 0
  | t :: ts => t.2 * monoR xs t.1 + polyR xs ts

/-- 点が箱に入る：`D·xⱼ ∈ B[j]`（長さも同じ）。 -/
def BoxMem (D : ℝ) (xs : List ℝ) (B : List Iv) : Prop :=
  List.Forall₂ (fun x I => IvMem (D * x) I) xs B

/-- 係数の区間の関係：指数が同じで `C·cf ∈ c`。 -/
def CoefRel (C : ℝ) (cs : List (List ℕ × ℝ)) (ts : List (List ℕ × Iv)) : Prop :=
  List.Forall₂ (fun a t => a.1 = t.1 ∧ IvMem (C * a.2) t.2) cs ts

theorem monoR_nil (e : List ℕ) : monoR [] e = 1 := by cases e <;> rfl

theorem monoR_cons_nil (x : ℝ) (xs : List ℝ) : monoR (x :: xs) [] = 1 := rfl

theorem polyR_cons (xs : List ℝ) (t : List ℕ × ℝ) (ts : List (List ℕ × ℝ)) :
    polyR xs (t :: ts) = t.2 * monoR xs t.1 + polyR xs ts := rfl

theorem ivM_mem {x y : ℝ} {I J : Iv} (hx : IvMem x I) (hy : IvMem y J) : IvMem (x * y) (ivM I J) :=
  ⟨mulLo_le hx hy, le_mulHi hx hy⟩

theorem ivPow_mem {y : ℝ} {I : Iv} (hy : IvMem y I) : ∀ n, IvMem (y ^ n) (ivPow I n)
  | 0 => by simp [ivPow, IvMem]
  | n + 1 => by
    rw [pow_succ']
    exact ivM_mem hy (ivPow_mem hy n)

theorem monoIv_mem {D : ℝ} {xs : List ℝ} {B : List Iv} (h : BoxMem D xs B) :
    ∀ e : List ℕ, IvMem (D ^ (tdegB B e) * monoR xs e) (monoIv B e) := by
  induction h with
  | nil => intro e; cases e <;> simp [tdegB, monoIv, monoR, IvMem]
  | @cons x I xs Is hx _ ih =>
    intro e
    cases e with
    | nil => simp [tdegB, monoIv, monoR, IvMem]
    | cons k es =>
      have e1 : D ^ (tdegB (I :: Is) (k :: es)) * monoR (x :: xs) (k :: es) =
          (D * x) ^ k * (D ^ (tdegB Is es) * monoR xs es) := by
        simp only [tdegB, monoR, pow_add, mul_pow]; ring
      rw [e1]
      exact ivM_mem (ivPow_mem hx k) (ih es)

theorem termIv_mem {D C cf : ℝ} {Dz : ℤ} (hD : (Dz : ℝ) = D) {xs : List ℝ} {B : List Iv}
    (h : BoxMem D xs B) {dm : ℕ} {e : List ℕ} {c : Iv} (hc : IvMem (C * cf) c)
    (hdeg : tdegB B e ≤ dm) :
    IvMem (C * D ^ dm * (cf * monoR xs e)) (termIv B Dz dm e c) := by
  unfold termIv
  have e1 : C * D ^ dm * (cf * monoR xs e) =
      (C * cf) * (D ^ (tdegB B e) * monoR xs e) * ((Dz ^ (dm - tdegB B e) : ℤ) : ℝ) := by
    push_cast
    rw [hD, ← Nat.add_sub_cancel' hdeg]
    simp only [Nat.add_sub_cancel_left, pow_add]
    ring
  rw [e1]
  exact ivMem_scale _ (ivM_mem hc (monoIv_mem h e))

theorem polyIv_mem {D C : ℝ} {Dz : ℤ} (hD : (Dz : ℝ) = D) {xs : List ℝ} {B : List Iv}
    (h : BoxMem D xs B) {dm : ℕ} {cs : List (List ℕ × ℝ)} {ts : List (List ℕ × Iv)}
    (hr : CoefRel C cs ts) (hdeg : degOk B dm ts = true) :
    IvMem (C * D ^ dm * polyR xs cs) (polyIv B Dz dm ts) := by
  unfold degOk at hdeg
  rw [List.all_eq_true] at hdeg
  induction hr with
  | nil => simp [polyR, polyIv, IvMem]
  | @cons a t cs ts hat _ ih =>
    have hd : tdegB B t.1 ≤ dm := by
      have := hdeg t (List.mem_cons_self ..)
      simpa using this
    have h1 := termIv_mem hD h hat.2 hd (cf := a.2)
    rw [← hat.1] at h1
    have h2 := ih (fun u hu => hdeg u (List.mem_cons_of_mem _ hu))
    have e1 : C * D ^ dm * polyR xs (a :: cs) =
        C * D ^ dm * (a.2 * monoR xs a.1) + C * D ^ dm * polyR xs cs := by
      rw [polyR_cons]; ring
    rw [e1]
    simp only [polyIv]
    rw [← hat.1]
    exact ivMem_add h1 h2

/-! ## 整数係数の多項式と係数の区間の検査 -/

/-- 整数係数の多項式の実数の値の並び。 -/
def castP (p : List (List ℕ × ℤ)) : List (List ℕ × ℝ) := p.map fun t => (t.1, (t.2 : ℝ))

theorem exact_rel (p : List (List ℕ × ℤ)) : CoefRel 1 (castP p) (exactTerms p) := by
  induction p with
  | nil => exact List.Forall₂.nil
  | cons t ts ih =>
    refine List.Forall₂.cons ⟨rfl, ?_⟩ ih
    simp [IvMem]

theorem le_maxDeg (B : List Iv) (p : List (List ℕ × ℤ)) : ∀ t ∈ p, tdegB B t.1 ≤ maxDeg B p := by
  induction p with
  | nil => simp
  | cons a as ih =>
    intro t ht
    simp only [maxDeg, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih t h) (le_max_right _ _)

theorem degOk_exact (B : List Iv) (p : List (List ℕ × ℤ)) :
    degOk B (maxDeg B p) (exactTerms p) = true := by
  unfold degOk exactTerms
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_map] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  exact decide_eq_true (le_maxDeg B p a ha)

/-- **係数の区間の検査の健全性。** -/
theorem coefOk_sound {D : ℝ} {Dz C : ℤ} (hD : (Dz : ℝ) = D) (hD0 : 0 < D) (hC : 0 ≤ C)
    {xs : List ℝ} {B : List Iv} (h : BoxMem D xs B) {p : List (List ℕ × ℤ)} {I : Iv}
    (hok : coefOk B Dz C p I = true) : IvMem (C * polyR xs (castP p)) I := by
  unfold coefOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  set dm := maxDeg B p
  set J := polyIv B Dz dm (exactTerms p)
  have hm := polyIv_mem hD h (exact_rel p) (degOk_exact B p) (dm := dm)
  rw [one_mul] at hm
  obtain ⟨m1, m2⟩ := hm
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hP : (0 : ℝ) < D ^ dm := pow_pos hD0 dm
  have a1 : ((I.lo * Dz ^ dm : ℤ) : ℝ) ≤ ((C * J.lo : ℤ) : ℝ) := by exact_mod_cast h1
  have a2 : ((C * J.hi : ℤ) : ℝ) ≤ ((I.hi * Dz ^ dm : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at a1 a2
  rw [hD] at a1 a2
  have b1 := mul_le_mul_of_nonneg_left m1 hC'
  have b2 := mul_le_mul_of_nonneg_left m2 hC'
  constructor
  · by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc hP
    nlinarith
  · by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc hP
    nlinarith

theorem coefsOk_sound {D : ℝ} {Dz C : ℤ} (hD : (Dz : ℝ) = D) (hD0 : 0 < D) (hC : 0 ≤ C)
    {xs : List ℝ} {B : List Iv} (h : BoxMem D xs B) :
    ∀ (ps : List (List (List ℕ × ℤ))) (Is : List Iv), coefsOk B Dz C ps Is = true →
      List.Forall₂ (fun p I => IvMem (C * polyR xs (castP p)) I) ps Is
  | [], [], _ => List.Forall₂.nil
  | p :: ps, I :: Is, hok => by
    simp only [coefsOk, Bool.and_eq_true] at hok
    exact List.Forall₂.cons (coefOk_sound hD hD0 hC h hok.1) (coefsOk_sound hD hD0 hC h ps Is hok.2)
  | [], _ :: _, hok => by simp [coefsOk] at hok
  | _ :: _, [], hok => by simp [coefsOk] at hok

end

end PackLean.NS5L
