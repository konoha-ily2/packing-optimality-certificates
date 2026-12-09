import PackLean.A15.Poly6
import PackLean.A15.LocCore
import PackLean.A15.GRoot

/-!
# A15 stage 1: local-region soundness -- part 2: substitute items (N3, `sur_spec`)

Design notes §4.2, §7, §16.5 (`plan/A15_design.md`, authors' working notes). If `surOk tube e ents p = true`, then at points with x₅ = gX,
for the substitute polynomial Pm (`pmOf ents`, 5 variables) and the sum E of rad over ζ-degree ≥ 1 (`eOf tube ents`),

  Pm(x) − r·E ≤ 2^e · p(x)

(provided the values of the ζ-degree-0 monomials are ≥ 0 and the absolute values of the ζ-degree ≥ 1 monomials are ≤ r).

* `pv_by_coef`: the value of the 6-variable p is Σ_m a_m(x₅)·x^m (m ranges over the 5-variable monomials of the table, without repetition).
* `ent_le`: the inequality for each row (`entOk` with `gIv_spec`, `cof_zero`).
* `itemOf_eq`: the item passed to the checker is (splitP Pm).1 and (splitP Pm).2 − E.
-/

namespace PackLean.A15

open PackLean.D40 (Poly Mono padd psum nth zdeg splitP)
open PackLean.Formal.TetintPoly
open PackLean.A12

noncomputable section

/-! ## 1. Definitions -/

/-- Substitute polynomial Pm = Σ mid·x^m (5 variables). -/
def pmOf (ents : List SEnt) : Poly :=
  psum (ents.map fun x => if x.2.1 == 0 then [] else [(x.1, x.2.1)])

/-- E = Σ_{ζ-degree ≥ 1} rad. -/
def eOf (tube : Bool) (ents : List SEnt) : Int :=
  (ents.filter (fun x => zdeg tube x.1 != 0)).foldl (fun a x => a + x.2.2.1) 0

theorem itemOf_eq (tube : Bool) (ents : List SEnt) :
    itemOf tube ents = ((splitP tube (pmOf ents)).1,
      padd (splitP tube (pmOf ents)).2 (pconst6 (-(eOf tube ents)))) := rfl

/-! ## 2. List tools -/

theorem eraseDups_len_le {α : Type*} [BEq α] (n : ℕ) :
    ∀ (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length := by
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as => simp at hl
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      have h1 := List.length_filter_le (fun b => !b == a) as
      have := ih (as.filter fun b => !b == a) (by simp only [List.length_cons] at hl; omega)
      omega

theorem nodup_of_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (n : ℕ) :
    ∀ (l : List α), l.length ≤ n → l.eraseDups.length = l.length → l.Nodup := by
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil => simp
    | cons a as => simp at hl
  | succ n ih =>
    intro l hl he
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.length_cons, List.length_cons] at he
      have h1 := List.length_filter_le (fun b => !b == a) as
      have h2 := eraseDups_len_le (as.filter fun b => !b == a).length
        (as.filter fun b => !b == a) le_rfl
      have hf : (as.filter fun b => !b == a).length = as.length := by omega
      have hall := List.length_filter_eq_length_iff.1 hf
      have heq : as.filter (fun b => !b == a) = as := List.filter_eq_self.2 hall
      rw [List.nodup_cons]
      refine ⟨fun ha => ?_, ?_⟩
      · have := hall a ha; simp at this
      · have := ih (as.filter fun b => !b == a) (by simp only [List.length_cons] at hl; omega)
          (by omega)
        rwa [heq] at this

theorem sum_ite_nodup {α : Type*} [DecidableEq α] (f : α → ℝ) (a : α) :
    ∀ (l : List α), l.Nodup → a ∈ l → (l.map fun m => if a = m then f m else 0).sum = f a
  | [], _, ha => by simp at ha
  | b :: l, hn, ha => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases hab : a = b
    · subst hab
      have : (l.map fun m => if a = m then f m else 0) = l.map fun _ => (0 : ℝ) :=
        List.map_congr_left fun m hm => if_neg fun h => hn.1 (by subst h; exact hm)
      rw [if_pos rfl, this]; simp
    · rw [if_neg hab, sum_ite_nodup f a l hn.2 ((List.mem_cons.1 ha).resolve_left hab)]; ring

theorem sum_ent_le {ι : Type*} (F G H : ι → ℝ) (r c : ℝ) :
    ∀ l : List ι, (∀ x ∈ l, F x - H x * r ≤ c * G x) →
      (l.map F).sum - r * (l.map H).sum ≤ c * (l.map G).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := sum_ent_le F G H r c l fun y hy => h y (List.mem_cons_of_mem _ hy)
    linarith

/-! ## 3. Splitting the coefficients -/

theorem upEval_upMono (j : ℕ) (c : ℤ) (t : ℝ) : upEval (upMono j c) t = c * t ^ j := by
  simp only [upMono, upEval_append, upEval_replicate_zero, List.length_replicate, upEval_cons,
    upEval_nil]
  ring

theorem coefAt_foldl (m : Mono) (t : ℝ) : ∀ (p : Poly) (acc : UP),
    upEval (p.foldl (fun acc x => if x.1.take 5 == m then upAdd acc (upMono (nth x.1 5 0) x.2)
      else acc) acc) t
      = upEval acc t + (p.map fun x => if x.1.take 5 = m then (x.2 : ℝ) * t ^ (nth x.1 5 0) else 0).sum
  | [], acc => by simp
  | x :: p, acc => by
    rw [List.foldl_cons, coefAt_foldl m t p, List.map_cons, List.sum_cons]
    by_cases h : x.1.take 5 = m
    · have hb : (x.1.take 5 == m) = true := by simpa using h
      rw [if_pos hb, if_pos h, upEval_add, upEval_upMono]; ring
    · have hb : (x.1.take 5 == m) = false := by simpa using h
      rw [if_neg (by simp [hb]), if_neg h]; ring

theorem coef_mul (p : Poly) (m : Mono) (x : ℕ → ℝ) :
    upEval (coefAt p m) (x 5) * mval m x
      = (p.map fun e => if e.1.take 5 = m then (e.2 : ℝ) * x 5 ^ nth e.1 5 0 * mval m x
          else 0).sum := by
  unfold coefAt
  rw [coefAt_foldl, upEval_nil, zero_add, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro e _
  split_ifs <;> ring

theorem mval_six (e : Mono) (he : e.length = 6) (x : ℕ → ℝ) :
    mval e x = mval (e.take 5) x * x 5 ^ (nth e 5 0) := by
  rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, _ | ⟨g, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at he <;> try omega
  simp [mval, nth]
  ring

/-- The value of p via the coefficients of the table monomials. -/
theorem pv_by_coef (x : ℕ → ℝ) (ms : List Mono) (hn : ms.Nodup) (p : Poly)
    (hp : ∀ e ∈ p, e.1.length = 6 ∧ e.1.take 5 ∈ ms) :
    pv p x = (ms.map fun m => upEval (coefAt p m) (x 5) * mval m x).sum := by
  simp only [coef_mul]
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [pv_cons, ih (fun e' he' => hp e' (List.mem_cons_of_mem _ he'))]
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add]
    rw [sum_ite_nodup (fun m => (e.2 : ℝ) * x 5 ^ nth e.1 5 0 * mval m x) (e.1.take 5) ms hn
      (hp e (by simp)).2]
    rw [mval_six e.1 (hp e (by simp)).1]
    ring

theorem pv_pmOf (x : ℕ → ℝ) (ents : List SEnt) :
    pv (pmOf ents) x = (ents.map fun e => (e.2.1 : ℝ) * mval e.1 x).sum := by
  rw [pmOf, pv_psum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split_ifs with h
  · simp only [beq_iff_eq] at h; simp [h]
  · simp

theorem eOf_foldl (tube : Bool) : ∀ (l : List SEnt) (acc : ℤ),
    (((l.filter (fun x => zdeg tube x.1 != 0)).foldl (fun a x => a + x.2.2.1) acc : ℤ) : ℝ)
      = acc + (l.map fun x => if zdeg tube x.1 = 0 then (0 : ℝ) else (x.2.2.1 : ℝ)).sum
  | [], acc => by simp
  | x :: l, acc => by
    by_cases hz : zdeg tube x.1 = 0
    · rw [List.filter_cons_of_neg (by simp [hz]), eOf_foldl tube l acc]
      simp [hz]
    · rw [List.filter_cons_of_pos (by simp [hz]), List.foldl_cons, eOf_foldl tube l]
      simp only [List.map_cons, List.sum_cons, if_neg hz]
      push_cast
      ring

theorem eOf_eq (tube : Bool) (ents : List SEnt) :
    (eOf tube ents : ℝ) = (ents.map fun x => if zdeg tube x.1 = 0 then (0 : ℝ) else (x.2.2.1 : ℝ)).sum := by
  rw [eOf, eOf_foldl]; simp

/-! ## 4. Inequality for each row -/

theorem ent_le {tube : Bool} {e : ℕ} {ent : SEnt} {a : UP} (h : entOk tube e ent a = true)
    {r v : ℝ} (hr : 0 ≤ r) (h0 : zdeg tube ent.1 = 0 → 0 ≤ v) (h1 : zdeg tube ent.1 ≠ 0 → |v| ≤ r) :
    (ent.2.1 : ℝ) * v - (if zdeg tube ent.1 = 0 then (0 : ℝ) else (ent.2.2.1 : ℝ)) * r
      ≤ (2 : ℝ) ^ e * upEval a gX * v := by
  obtain ⟨m, mid, rad, w⟩ := ent
  simp only at h0 h1 ⊢
  have hD : (0 : ℝ) < (gD : ℝ) ^ a.length := pow_pos gD_pos _
  have hiv := gIv_spec a
  have he : (0 : ℝ) < 2 ^ e := by positivity
  simp only [entOk] at h
  by_cases hz : zdeg tube m = 0
  · simp only [hz, beq_self_eq_true, if_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    simp only [hz, if_true, zero_mul, sub_zero]
    rcases h with ⟨hm, hc⟩ | ⟨_, hle⟩
    · rw [hm, cof_zero hc]; simp
    · have hv := h0 hz
      have hle' : (mid : ℝ) * (gD : ℝ) ^ a.length ≤ ((gIv a).1 : ℝ) * 2 ^ e := by exact_mod_cast hle
      have hmid : (mid : ℝ) ≤ 2 ^ e * upEval a gX := by
        by_contra hc
        push_neg at hc
        have := mul_le_mul_of_nonneg_right hiv.1 he.le
        nlinarith
      nlinarith
  · have hz' : (zdeg tube m == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [hz, if_false]
    obtain ⟨⟨hrad, hle⟩, hge⟩ := h
    have hle' : (mid : ℝ) * (gD : ℝ) ^ a.length ≤ ((gIv a).1 : ℝ) * 2 ^ e := by exact_mod_cast hle
    have hge' : ((gIv a).2 : ℝ) * 2 ^ e ≤ ((mid : ℝ) + rad) * (gD : ℝ) ^ a.length := by
      exact_mod_cast hge
    have hrad' : (0 : ℝ) ≤ rad := by exact_mod_cast hrad
    have hmid : (mid : ℝ) ≤ 2 ^ e * upEval a gX := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hiv.1 he.le
      nlinarith
    have hmid2 : 2 ^ e * upEval a gX ≤ (mid : ℝ) + rad := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hiv.2 he.le
      nlinarith
    obtain ⟨hv1, hv2⟩ := abs_le.1 (h1 hz)
    nlinarith [mul_nonneg (sub_nonneg.2 hmid) (by linarith : (0 : ℝ) ≤ v + r),
      mul_nonneg (by linarith : (0 : ℝ) ≤ mid + rad - 2 ^ e * upEval a gX) hr]

/-! ## 5. N3 -/

/-- **N3: soundness of the substitute items**. -/
theorem sur_spec {tube : Bool} {e : ℕ} {ents : List SEnt} {p : Poly} (h : surOk tube e ents p = true)
    {x : ℕ → ℝ} (hg : x 5 = gX) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ m : Mono, m.length = 5 → zdeg tube m = 0 → 0 ≤ mval m x)
    (h1 : ∀ m : Mono, m.length = 5 → zdeg tube m ≠ 0 → |mval m x| ≤ r) :
    pv (pmOf ents) x - r * eOf tube ents ≤ 2 ^ e * pv p x := by
  simp only [surOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hnd, hlen⟩, hp⟩, hent⟩ := h
  have hn : (ents.map (·.1)).Nodup := nodup_of_eraseDups _ _ le_rfl hnd
  rw [pv_by_coef x _ hn p (fun e he => hp e he), pv_pmOf, eOf_eq, List.map_map]
  apply sum_ent_le
  intro ent hent'
  have hl5 : ent.1.length = 5 := hlen ent.1 (List.mem_map_of_mem hent')
  have := ent_le (hent ent hent') hr (h0 ent.1 hl5) (h1 ent.1 hl5) (v := mval ent.1 x)
  simp only [Function.comp, hg]
  linarith

end

end PackLean.A15
