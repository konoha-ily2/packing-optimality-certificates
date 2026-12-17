import p4_tetra6_cell_equality_1217_astra

namespace TetraSixEquality
open scoped BigOperators

structure CriticalLayout (s : ℝ) {n : ℕ} (x : Fin n → Fin 4 → ℝ) where
  p : Fin n
  q : Fin n
  distinct : p ≠ q
  inner : InnerPair s (x p) (x q)
  outer : Fin 4 → Fin n
  outer_injective : Function.Injective outer
  outer_apices : ∀ i, outer i ≠ p ∧ outer i ≠ q ∧ Apex s (x (outer i)) i
  exhaustive : ∀ k, k=p ∨ k=q ∨ ∃ i, outer i=k

/- At the six-ball threshold there are exactly six centres, the four apices
and the two inner centres displayed by InnerPair, with no other possibilities. -/
set_option maxHeartbeats 1000000 in
theorem all_critical_centres {n : ℕ} (hn : 6 ≤ n) {s : ℝ} (hs : 0 < s)
    (x : Fin n → Fin 4 → ℝ) (xp : ∀ n i, 0 ≤ x n i)
    (xs : ∀ n, ∑ i,x n i=7*s) (hd : ∀ n m, n ≠ m → Sep s (x n) (x m)) :
    n=6 ∧ Nonempty (CriticalLayout s x) := by
  classical
  have H (k : Fin n) : ∃ t : Option (Fin 4), TetraSix.Cell s (x k) t ∧
      (t=none ↔ IsInner s (x k)) := by
    by_cases z : IsInner s (x k)
    · exact ⟨none,z,by simp [z]⟩
    · obtain ⟨t,ht⟩ := TetraSix.cover s (x k)
      cases t with
      | none => exact False.elim (z ht)
      | some i => exact ⟨some i,ht,by simp [z]⟩
  choose f hf hnone using H
  have same_none (j k : Fin n) (jk : j ≠ k) (eq : f j=f k) : f j=none := by
    cases c : f j with
    | none => rfl
    | some i =>
      have c' : f k=some i := eq.symm.trans c
      have A : TetraSix.Cell s (x j) (some i) := c ▸ hf j
      have B : TetraSix.Cell s (x k) (some i) := c' ▸ hf k
      rcases outer_pair hs (xp j) (xp k) (xs j) (xs k) A B (hd j k jk) with u | u
      · have e := c'.symm.trans ((hnone k).2 u.2); simp at e
      · have e := c.symm.trans ((hnone j).2 u.2); simp at e
  obtain ⟨p,q,pq,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  have pn : f p=none := same_none p q pq eq
  have qn : f q=none := eq.symm.trans pn
  have pH := (hnone p).1 pn
  have qH := (hnone q).1 qn
  obtain ⟨P⟩ := inner_pair (xp p) (xp q) (xs p) (xs q) pH qH (hd p q pq)
  have no_third (k : Fin n) (pk : p ≠ k) (qk : q ≠ k) (kn : f k=none) : False := by
    have kH := (hnone k).1 kn
    obtain ⟨A⟩ := inner_pair (xp p) (xp k) (xs p) (xs k) pH kH (hd p k pk)
    obtain ⟨B⟩ := inner_pair (xp q) (xp k) (xs q) (xs k) qH kH (hd q k qk)
    let j := P.perm 0
    rcases inner_pair_cover B j with z | z
    · exact inner_pair_not_both hs P j ⟨P.x0,z⟩
    · exact inner_pair_not_both hs A j ⟨P.x0,z⟩
  have only₂ (k : Fin n) (hp : k ≠ p) (hn : f k=none) : k=q := by
    by_contra hq
    exact no_third k hp.symm (fun e => hq e.symm) hn
  let tag : Fin n → Option (Option (Fin 4)) := fun k =>
    if k=p then none else some (f k)
  have inj : Function.Injective tag := by
    intro j k e
    by_cases hj : j=p <;> by_cases hk : k=p
    · exact hj.trans hk.symm
    · simp [tag,hj,hk] at e
    · simp [tag,hj,hk] at e
    · simp only [tag,ite_eq_right hj,ite_eq_right hk,Option.some.injEq] at e
      by_contra jk
      have jn := same_none j k jk e
      exact jk ((only₂ j hj jn).trans (only₂ k hk (e.symm.trans jn)).symm)
  have surj : Function.Surjective tag := by
    by_contra h
    have v := Fintype.card_lt_of_injective_not_surjective tag inj h
    simp at v
    omega
  have nc : n=6 := by
    have h := Fintype.card_le_of_injective tag inj
    simp at h
    exact le_antisymm h hn
  have outer_choice (i : Fin 4) : ∃ u, f u=some i ∧ Apex s (x u) i := by
    obtain ⟨u,hu⟩ := surj (some (some i))
    have un : f u=some i := by
      by_cases hup : u=p
      · simp [tag,hup] at hu
      · simpa only [tag,ite_eq_right hup,Option.some.injEq] using hu
    have ucell : TetraSix.Cell s (x u) (some i) := un ▸ hf u
    obtain ⟨w,wn,w3⟩ : ∃ w, f w=none ∧ x w i=3*s := by
      rcases inner_pair_cover P i with h | h
      · exact ⟨p,pn,h⟩
      · exact ⟨q,qn,h⟩
    have une : u ≠ w := by
      intro e
      rw [e,wn] at un
      simp at un
    have wH := (hnone w).1 wn
    have wcell : TetraSix.Cell s (x w) (some i) := ⟨w3.ge,fun j => (wH j).trans w3.ge⟩
    refine ⟨u,un,?_⟩
    rcases outer_pair hs (xp u) (xp w) (xs u) (xs w) ucell wcell (hd u w une) with a | a
    · exact a.1
    · exact False.elim (by have k := a.1.1; linarith only [k,w3,hs])
  choose U ulabel uapex using outer_choice
  have uinj : Function.Injective U := by
    intro i j e
    have a := (ulabel i).symm.trans (congrArg f e)
    simpa only [ulabel j,Option.some.injEq] using a
  have unequal (i : Fin 4) (k : Fin n) (h : f k=none) : U i ≠ k := by
    intro e
    have b := (ulabel i).symm.trans ((congrArg f e).trans h)
    simp at b
  refine ⟨nc,⟨⟨p,q,pq,P,U,uinj,fun i => ⟨unequal i p pn,unequal i q qn,uapex i⟩,?_⟩⟩⟩
  intro k
  by_cases kp : k=p
  · exact Or.inl kp
  cases qk : f k with
  | none => exact Or.inr (Or.inl (only₂ k kp qk))
  | some i =>
    refine Or.inr (Or.inr ⟨i,?_⟩)
    by_contra e
    have a := same_none (U i) k e ((ulabel i).trans qk.symm)
    have b := (ulabel i).symm.trans a
    simp at b

#print axioms all_critical_centres
end TetraSixEquality
