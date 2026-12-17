import p4_extra_piece_gap_verified_1217_astra

/-! Stage 5z: quadratic geometry of a single flag cell and the sharp
near-centre estimate, independent of a choice of dimension. -/
namespace P4SharpExtra
open scoped InnerProductSpace BigOperators Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def mix (t : ℝ) (x y : V) : V := t • x + (1-t) • y

theorem mix_sub_right (t : ℝ) (x y z : V) : mix t x y - z = mix t (x-z) (y-z) := by
  unfold mix
  simp only [smul_sub, sub_add_sub_comm]
  rw [← add_smul, show t+(1-t)=1 by ring,one_smul]

theorem sub_mix_right (t : ℝ) (x y z : V) : z - mix t x y = mix t (z-x) (z-y) := by
  unfold mix
  simp only [smul_sub, sub_add_sub_comm]
  rw [← add_smul, show t+(1-t)=1 by ring,one_smul]

theorem norm_sq_mix (t : ℝ) (x y : V) :
    ‖mix t x y‖^2 = t*‖x‖^2+(1-t)*‖y‖^2-t*(1-t)*‖x-y‖^2 := by
  unfold mix
  rw [norm_add_sq_real,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem norm_sq_mix_le {t : ℝ} (ht0 : 0  ≤  t) (ht1 : t  ≤  1) (x y : V) :
    ‖mix t x y‖^2  ≤  t*‖x‖^2+(1-t)*‖y‖^2 := by
  rw [norm_sq_mix]
  exact sub_le_self _ (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _))

theorem sqdist_mix_left {t : ℝ} (ht0 : 0  ≤  t) (ht1 : t  ≤  1) (x y z : V) :
    ‖mix t x y-z‖^2  ≤  t*‖x-z‖^2+(1-t)*‖y-z‖^2 := by
  rw [mix_sub_right]; exact norm_sq_mix_le ht0 ht1 _ _

theorem sqdist_mix_right {t : ℝ} (ht0 : 0  ≤  t) (ht1 : t  ≤  1) (x y z : V) :
    ‖z-mix t x y‖^2  ≤  t*‖z-x‖^2+(1-t)*‖z-y‖^2 := by
  rw [sub_mix_right]; exact norm_sq_mix_le ht0 ht1 _ _

theorem convex_sqdist_le (z : V) (r : ℝ) : Convex ℝ {x : V | ‖x-z‖^2  ≤  r} := by
  intro x hx y hy a b ha hb hab
  have hb' : b=1-a := by linarith
  have ha' : a ≤ 1 := by linarith
  rw [hb']
  change ‖mix a x y-z‖^2 ≤ r
  have hx' : ‖x-z‖^2 ≤ r := hx
  have hy' : ‖y-z‖^2 ≤ r := hy
  nlinarith only [sqdist_mix_left ha ha' x y z, mul_le_mul_of_nonneg_left hx' ha,
    mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr ha')]

theorem convex_anchor_inner_le (v : V) (r : ℝ) : Convex ℝ {x : V | ⟪v,x⟫_ℝ  ≤  r} := by
  intro x hx y hy a b ha hb hab
  change ⟪v,a • x+b • y⟫_ℝ ≤ r
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hx' : ⟪v,x⟫_ℝ ≤ r := hx
  have hy' : ⟪v,y⟫_ℝ ≤ r := hy
  nlinarith only [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb,
    congrArg (fun t : ℝ=> t*r) hab]

theorem convex_normsq_le_inner (v : V) : Convex ℝ {x : V | ‖x‖^2 ≤ ⟪v,x⟫_ℝ} := by
  intro x hx y hy a b ha hb hab
  have hb' : b=1-a := by linarith
  have ha' : a ≤ 1 := by linarith
  rw [hb']
  change ‖mix a x y‖^2 ≤ ⟪v,a • x+(1-a) • y⟫_ℝ
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hx' : ‖x‖^2 ≤ ⟪v,x⟫_ℝ := hx
  have hy' : ‖y‖^2 ≤ ⟪v,y⟫_ℝ := hy
  linarith only [norm_sq_mix_le ha ha' x y, mul_le_mul_of_nonneg_left hx' ha,
    mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr ha')]

theorem outer_radial {b k : ℝ} (hb0 : 0  ≤  b) (hb1 : b  ≤  1)
    (v z : V) (hv : ‖v‖^2=1) (hn : ‖z‖^2 ≤ 1-k) (hi : ⟪v,z⟫_ℝ ≤ 1-k) :
    ‖mix (1-b) v z‖^2 ≤ 1-k*b*(2-b) := by
  unfold mix
  rw [norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right,hv]
  have hbsub : 0 ≤ 1-b := sub_nonneg.mpr hb1
  nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg (1-(1-b))),
    mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 2*((1-b)*(1-(1-b))) by
        have H : 0 ≤ 1-(1-b) := by linarith
        exact mul_nonneg (by norm_num) (mul_nonneg hbsub H))]

private theorem low_anchor_side {a b : ℝ}
    (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (_hb1 : b ≤ 1)
    (h : (1:ℝ)/2 ≤ a*(1-b)+b*(1-a)) :
    (0<a ∧ b ≤ 1/2) ∨ (0<b ∧ a ≤ 1/2) := by
  by_cases hb : b ≤ 1/2
  · by_cases ha : 0<a
    · exact Or.inl ⟨ha,hb⟩
    · have haz : a=0 := by linarith
      exact Or.inr ⟨by nlinarith only [h,haz],by linarith⟩
  · have hb' : (1:ℝ)/2 < b := lt_of_not_ge hb
    right
    refine ⟨by linarith,?_⟩
    by_contra! han
    nlinarith only [h,mul_pos (sub_pos.mpr han) (sub_pos.mpr hb')]

/-- If a normalized same-cell separation has squared length at least s
above the explicit threshold, one point has squared norm at most 1-s. -/
theorem near_centre_same_cell {k s a b : ℝ} {v z w : V}
    (hk0 : 0 ≤ k) (hk1 : k<1) (hs : (1+k)/2 ≤ s)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hvg : ‖v-z‖^2 ≤ 1) (hvh : ‖v-w‖^2 ≤ 1) (hgh : ‖z-w‖^2 ≤ k)
    (hax : ‖v-mix a v z‖^2 ≤ 1-‖mix a v z‖^2)
    (hay : ‖v-mix b v w‖^2 ≤ 1-‖mix b v w‖^2)
    (hsep : s ≤ ‖mix a v z-mix b v w‖^2) :
    ‖mix a v z‖^2 ≤ 1-s ∨ ‖mix b v w‖^2 ≤ 1-s := by
  have core {A B : ℝ} (Z W : V)
      (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
      (hvZ : ‖v-Z‖^2 ≤ 1) (hvW : ‖v-W‖^2 ≤ 1) (hZW : ‖Z-W‖^2 ≤ k)
      (hW : ‖v-mix B v W‖^2 ≤ 1-‖mix B v W‖^2)
      (hAB : s ≤ ‖mix A v Z-mix B v W‖^2)
      (hAl : 0<A) (hBl : B ≤ 1/2) : ‖mix B v W‖^2 ≤ 1-s := by
    have hZV : ‖Z-v‖^2 ≤ 1 := by simpa only [norm_sub_rev Z v] using hvZ
    have H1 : ‖v-mix B v W‖^2 ≤ 1-B := by
      have H := sqdist_mix_right hB0 hB1 v W v
      rw [sub_self,norm_zero] at H
      nlinarith only [H,mul_le_mul_of_nonneg_left hvW (sub_nonneg.mpr hB1)]
    have H2 : ‖Z-mix B v W‖^2 ≤ B+(1-B)*k := by
      nlinarith only [sqdist_mix_right hB0 hB1 v W Z,
        mul_le_mul_of_nonneg_left hZV hB0,mul_le_mul_of_nonneg_left hZW (sub_nonneg.mpr hB1)]
    have H3 := (hAB.trans (sqdist_mix_left hA0 hA1 v Z (mix B v W)))
    have P : s ≤ (1-B)+B*k := by
      have T1 := mul_le_mul_of_nonneg_left H1 hA0
      have T2 := mul_le_mul_of_nonneg_left H2 (sub_nonneg.mpr hA1)
      have T3 := mul_nonneg (sub_nonneg.mpr hA1)
        (mul_nonneg (show 0 ≤ 1-2*B by linarith) (show 0 ≤ 1-k by linarith))
      nlinarith only [H3,T1,T2,T3,mul_nonneg (mul_nonneg hA0 hB0) hk0]
    have H4 : ‖Z-mix B v W‖^2 ≤ s := by
      linarith only [H2,P,hs]
    have H5 : s  ≤  ‖v-mix B v W‖^2 := by
      by_contra! H
      have T1 := mul_lt_mul_of_pos_left H hAl
      have T2 := mul_le_mul_of_nonneg_left H4 (sub_nonneg.mpr hA1)
      nlinarith only [H3,T1,T2]
    linarith only [H5,hW]
  have hab : (1:ℝ)/2 ≤ a*(1-b)+b*(1-a) := by
    have hZv : ‖z-v‖^2 ≤ 1 := by simpa only [norm_sub_rev z v] using hvg
    have H1 : ‖v-mix b v w‖^2 ≤ 1-b := by
      have H := sqdist_mix_right hb0 hb1 v w v
      rw [sub_self,norm_zero] at H
      nlinarith only [H,mul_le_mul_of_nonneg_left hvh (sub_nonneg.mpr hb1)]
    have H2 : ‖z-mix b v w‖^2 ≤ b+(1-b)*k := by
      nlinarith only [sqdist_mix_right hb0 hb1 v w z,
        mul_le_mul_of_nonneg_left hZv hb0,mul_le_mul_of_nonneg_left hgh (sub_nonneg.mpr hb1)]
    have H3 := hsep.trans (sqdist_mix_left ha0 ha1 v z (mix b v w))
    by_contra! H
    have hP : 0 ≤ a*b := mul_nonneg ha0 hb0
    have T1 := mul_le_mul_of_nonneg_left H1 ha0
    have T2 := mul_le_mul_of_nonneg_left H2 (sub_nonneg.mpr ha1)
    have T3 := mul_pos (sub_pos.mpr H) (sub_pos.mpr hk1)
    nlinarith only [H3,T1,T2,T3,mul_nonneg hP hk0,hs]
  rcases low_anchor_side ha0 ha1 hb0 hb1 hab with h | h
  · exact Or.inr (core z w ha0 ha1 hb0 hb1 hvg hvh hgh hay hsep h.1 h.2)
  · exact Or.inl (core w z hb0 hb1 ha0 ha1 hvh hvg
      (by simpa only [norm_sub_rev w z] using hgh) hax
      (by simpa only [norm_sub_rev (mix b v w) (mix a v z)] using hsep) h.1 h.2)

#print axioms outer_radial
#print axioms near_centre_same_cell
open P4SimplexCell P4SimplexCentre P4SimplexPigeonhole
section Flags

variable {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → V)
  (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
  (hv2 : ∀ i j, i≠j → ⟪v i,v j⟫_ℝ= -1/(d:ℝ))

noncomputable def gapK (d : ℕ) : ℝ := ((d:ℝ)+1)/(2*(d:ℝ))

theorem gapK_bounds (hd : 2 ≤ d) : (1:ℝ)/2 ≤ gapK d ∧ gapK d ≤ 3/4 := by
  have hr : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0<2*(d:ℝ) := by linarith
  unfold gapK
  exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩

def flagRest (v : Fin (d+1)→V) (i : Fin (d+1)) : Set V :=
  {x | ∃ A : Finset (Fin (d+1)), i∈A ∧ A≠{i} ∧ generator v A=x}

theorem flagRest_nonempty (hd : 2 ≤ d) (v : Fin (d+1)→V) (i : Fin (d+1)) :
    (flagRest v i).Nonempty := by
  refine ⟨generator v Finset.univ,Finset.univ,Finset.mem_univ _,?_,rfl⟩
  intro he
  have hc := congrArg Finset.card he
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at hc
  omega

theorem range_cellGenerator_eq (v : Fin (d+1)→V) (i : Fin (d+1)) :
    Set.range (cellGenerator v i) = insert (v i) (flagRest v i) := by
  classical
  ext x
  constructor
  · rintro ⟨A,rfl⟩
    by_cases H : insert i A={i}
    · apply Set.mem_insert_iff.mpr
      left
      simp [cellGenerator,H,generator]
    · exact Set.mem_insert_of_mem _ ⟨insert i A,Finset.mem_insert_self _ _,H,rfl⟩
  · intro H
    rcases Set.mem_insert_iff.mp H with rfl | ⟨A,hA,_,rfl⟩
    · exact ⟨∅,by simp [cellGenerator,generator]⟩
    · exact ⟨A,by simp [cellGenerator,Finset.insert_eq_of_mem hA]⟩

theorem flag_point_mix (hd : 2 ≤ d) (v : Fin (d+1)→V) (i : Fin (d+1))
    {x : V} (hx : x ∈ convexHull ℝ (Set.range (cellGenerator v i))) :
    ∃ a : ℝ, ∃ z ∈ convexHull ℝ (flagRest v i), 0 ≤ a ∧ a ≤ 1 ∧ x=mix a (v i) z := by
  rw [range_cellGenerator_eq,convexHull_insert (flagRest_nonempty hd v i)] at hx
  obtain ⟨p,hp,z,hz,a,b,ha,hb,hab,hr⟩ := mem_convexJoin.mp hx
  have hp' := Set.mem_singleton_iff.mp hp
  subst p
  have hb' : b=1-a := by linarith
  exact ⟨a,z,hz,ha,by linarith,by simpa only [mix,hb'] using hr.symm⟩

include hd hv1 hv2 in
theorem generator_anchor_inner {i : Fin (d+1)} {A : Finset (Fin (d+1))}
    (hi : i∈A) : ⟪v i,generator v A⟫_ℝ=‖generator v A‖^2 := by
  classical
  have hp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hA : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  have hsum : ⟪v i,∑ j∈A,v j⟫_ℝ = (1+1/(d:ℝ))-(A.card:ℝ)/(d:ℝ) := by
    simpa only [Finset.sum_singleton,Finset.singleton_inter_of_mem hi,Finset.card_singleton,
      Nat.cast_one,one_mul] using sum_gram v {i} A (gram_regular_form v hv1 hv2)
  rw [generator_normsq hd v hv1 hv2 ⟨i,hi⟩,generator,real_inner_smul_right,hsum]
  field_simp

private theorem card_two_of_not_singleton {i : Fin (d+1)} {A : Finset (Fin (d+1))}
    (hi : i∈A) (hne : A≠{i}) : 2 ≤ A.card := by
  have hs : ({i} : Finset (Fin (d+1))) ⊂ A :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi,Ne.symm hne⟩
  have ht : 1<A.card := by simpa using Finset.card_lt_card hs
  omega

include hd hv1 hv2 in
theorem generator_nonanchor_sqnorm {i : Fin (d+1)} {A : Finset (Fin (d+1))}
    (hi : i∈A) (hne : A≠{i}) : ‖generator v A‖^2 ≤ 1-gapK d := by
  have hc : (2:ℝ) ≤ A.card := by exact_mod_cast card_two_of_not_singleton hi hne
  have hdp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hv := div_le_div_of_nonneg_left (show 0 ≤ (d:ℝ)+1 by positivity) (by norm_num : (0:ℝ)<2) hc
  rw [generator_normsq hd v hv1 hv2 ⟨i,hi⟩]
  apply (div_le_iff₀ hdp).2
  have ht : (1-gapK d)*(d:ℝ) = ((d:ℝ)+1)/2-1 := by
    unfold gapK
    field_simp
    ring
  rw [ht]; linarith only [hv]

include hd hv1 hv2 in
theorem generator_nonanchor_sqdist {i : Fin (d+1)} {A B : Finset (Fin (d+1))}
    (hi : i∈A) (hj : i∈B) (hA : A≠{i}) (hB : B≠{i}) :
    ‖generator v A-generator v B‖^2 ≤ gapK d := by
  have ha : (2:ℝ) ≤ A.card := by exact_mod_cast card_two_of_not_singleton hi hA
  have hb : (2:ℝ) ≤ B.card := by exact_mod_cast card_two_of_not_singleton hj hB
  have hc : (1:ℝ) ≤ (A∩B).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hj⟩⟩ : 1 ≤ (A∩B).card)
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hC : (A.card:ℝ)+(B.card:ℝ)-2*((A∩B).card:ℝ) ≤ (A.card:ℝ)*(B.card:ℝ)/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),hc]
  rw [generator_distSq hd v ⟨i,hi⟩ ⟨i,hj⟩ hv1 hv2]
  calc
    distSq d A.card B.card (A∩B).card  ≤  ((d:ℝ)+1)*((A.card:ℝ)*(B.card:ℝ)/2) /
        ((d:ℝ)*(A.card:ℝ)*(B.card:ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
    _ = gapK d := by
      unfold gapK
      field_simp

include hd hv1 hv2 in
theorem flag_rest_geometry (i : Fin (d+1)) :
    (∀ z∈convexHull ℝ (flagRest v i), ‖z‖^2 ≤ 1-gapK d ∧ ⟪v i,z⟫_ℝ ≤ 1-gapK d) ∧
    (∀ z∈convexHull ℝ (flagRest v i), ∀ w∈convexHull ℝ (flagRest v i), ‖z-w‖^2 ≤ gapK d) := by
  constructor
  · intro z hz
    have h₁ : convexHull ℝ (flagRest v i) ⊆ {z : V | ‖z-(0:V)‖^2 ≤ 1-gapK d} := by
      apply convexHull_min _ (convex_sqdist_le 0 _)
      rintro _ ⟨A,hA,hne,rfl⟩
      simpa only [Set.mem_ofPred_eq,sub_zero] using generator_nonanchor_sqnorm hd v hv1 hv2 hA hne
    have h₂ : convexHull ℝ (flagRest v i) ⊆ {z : V | ⟪v i,z⟫_ℝ ≤ 1-gapK d} := by
      apply convexHull_min _ (convex_anchor_inner_le (v i) _)
      rintro _ ⟨A,hA,hne,rfl⟩
      change ⟪v i,generator v A⟫_ℝ ≤ 1-gapK d
      rw [generator_anchor_inner hd v hv1 hv2 hA]
      exact generator_nonanchor_sqnorm hd v hv1 hv2 hA hne
    exact ⟨by simpa only [Set.mem_ofPred_eq,sub_zero] using h₁ hz,h₂ hz⟩
  · intro z hz w hw
    have H (p : V) (hp : p∈flagRest v i) :
        convexHull ℝ (flagRest v i) ⊆ {x : V | ‖x-p‖^2 ≤ gapK d} := by
      apply convexHull_min _ (convex_sqdist_le p _)
      obtain ⟨B,hB,hBn,rfl⟩ := hp
      rintro _ ⟨A,hA,hAn,rfl⟩
      exact generator_nonanchor_sqdist hd v hv1 hv2 hA hB hAn hBn
    have H' : convexHull ℝ (flagRest v i) ⊆ {x : V | ‖x-w‖^2 ≤ gapK d} := by
      apply convexHull_min _ (convex_sqdist_le w _)
      intro p hp
      have hh : ‖w-p‖^2 ≤ gapK d := H p hp hw
      simpa only [Set.mem_ofPred_eq,norm_sub_rev p w] using hh
    exact H' hz

include hd hv1 hv2 in
theorem flag_full_geometry (i : Fin (d+1)) :
    (∀ z∈convexHull ℝ (Set.range (cellGenerator v i)), ‖v i-z‖^2 ≤ 1-‖z‖^2) ∧
    (∀ z∈convexHull ℝ (Set.range (cellGenerator v i)),
     ∀ w∈convexHull ℝ (Set.range (cellGenerator v i)), 1 ≤ ‖z-w‖ →
     (z=0 ∧ w=v i) ∨ (z=v i ∧ w=0)) := by
  have hv : ‖v i‖^2=1 := by rw [←real_inner_self_eq_norm_sq]; exact hv1 i
  constructor
  · intro z hz
    have H : convexHull ℝ (Set.range (cellGenerator v i)) ⊆ {z : V | ‖z‖^2 ≤ ⟪v i,z⟫_ℝ} := by
      apply convexHull_min _ (convex_normsq_le_inner (v i))
      rintro _ ⟨A,rfl⟩
      exact (generator_anchor_inner hd v hv1 hv2 (Finset.mem_insert_self i A)).ge
    have H' : ‖z‖^2 ≤ ⟪v i,z⟫_ℝ := H hz
    rw [norm_sub_sq_real,hv]
    linarith only [H']
  · intro z hz w hw h
    obtain ⟨a,ha,ha1,hae⟩ := full_hull_weights (cellGenerator v i) hz
    obtain ⟨b,hb,hb1,hbe⟩ := full_hull_weights (cellGenerator v i) hw
    have hne : (0:V)≠v i := by
      intro he
      rw [← he,norm_zero] at hv
      norm_num at hv
    rw [←hae,←hbe] at h ⊢
    exact mixture_unique_diameter (cellGenerator v i) (cellGenerator v i) a b hne
      ha hb ha1 hb1
      (fun A B => (generator_cell_geometry hd v hv1 hv2 (Finset.mem_insert_self i A)
        (Finset.mem_insert_self i B)).1)
      (fun A B => (generator_cell_geometry hd v hv1 hv2 (Finset.mem_insert_self i A)
        (Finset.mem_insert_self i B)).2) h

end Flags
#print axioms flag_rest_geometry
#print axioms flag_full_geometry


theorem flag_rest_subset (v : Fin (d+1)→V) (i : Fin (d+1)) :
    convexHull ℝ (flagRest v i) ⊆ convexHull ℝ (Set.range (cellGenerator v i)) := by
  apply convexHull_mono
  rw [range_cellGenerator_eq]
  exact fun _ h => Set.mem_insert_of_mem _ h

theorem no_extra_centres_of_scale {d n : ℕ} {S : ℝ} (hd : 2 ≤ d) (hn : d+2<n)
    (hS : 2 ≤ S) (hq : S^2 ≤ 8/(1+gapK d))
    (hrad : Real.sqrt (S^2-4) ≤ gapK d*(S-1))
    (v : Fin (d+1)→V) (x : Fin n→V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i≠j → ⟪v i,v j⟫_ℝ= -1/(d:ℝ))
    (hx : ∀ i, x i∈convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i≠j → 2 ≤ S*‖x i-x j‖) : False := by
  classical
  let k := gapK d
  have hklo : (1:ℝ)/2 ≤ k := (gapK_bounds hd).1
  have hkhi : k ≤ 3/4 := (gapK_bounds hd).2
  have hp : 0<S := by linarith
  have hpsq : 0<S^2 := by positivity
  have hs4 : 0 ≤ S^2-4 := by nlinarith only [mul_nonneg (show 0 ≤ S-2 by linarith) (show 0 ≤ S+2 by linarith)]
  let C := Real.sqrt (S^2-4)
  have hc0 : 0 ≤ C := Real.sqrt_nonneg _
  have hc2 : C^2=S^2-4 := Real.sq_sqrt hs4
  have hsqmax : S^2 ≤ 16/3 := by
    have hp' : 0<1+k := by linarith
    have hh : S^2*(1+k) ≤ 8 := (le_div_iff₀ hp').1 hq
    nlinarith only [hh,mul_nonneg (sq_nonneg S) (show 0 ≤ k-1/2 by linarith)]
  have hSmax : S<5/2 := by nlinarith only [hS,hsqmax,sq_nonneg (S-5/2)]
  have hcmax : C<4-S := by
    by_contra! H
    have ht := mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ C+(4-S) by linarith)
    nlinarith only [ht,hc2,hSmax]
  have hCL : 0<2-C := by linarith
  have hrho : (1+k)/2 ≤ (2/S)^2 := by
    have hh : S^2*(1+k) ≤ 8 := (le_div_iff₀ (by linarith : 0<1+k)).1 hq
    rw [div_pow]
    apply (le_div_iff₀ hpsq).2
    nlinarith only [hh]
  have hcov (i : Fin n) : ∃ j, x i∈convexHull ℝ (Set.range (cellGenerator v j)) := by
    obtain ⟨j,a,ha,ha1,hae⟩ := hull_point_has_cell_weights v (hx i)
    refine ⟨j,?_⟩
    rw [←hae]
    exact (convex_convexHull ℝ _).sum_mem (fun A _ => ha A) ha1
      (fun A _ => subset_convexHull ℝ _ ⟨A,rfl⟩)
  choose label hlabel using hcov
  obtain ⟨i,j,hij,hijL⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simpa using (show d+1<n by omega))
  let l := label i
  have Hx : x i∈convexHull ℝ (Set.range (cellGenerator v l)) := hlabel i
  have Hy : x j∈convexHull ℝ (Set.range (cellGenerator v l)) := by simpa only [l,hijL] using hlabel j
  obtain ⟨a,z,hz,ha0,ha1,hae⟩ := flag_point_mix hd v l Hx
  obtain ⟨b,w,hw,hb0,hb1,hbe⟩ := flag_point_mix hd v l Hy
  have Z := (flag_full_geometry hd v hv1 hv2 l).1 z (flag_rest_subset v l hz)
  have W := (flag_full_geometry hd v hv1 hv2 l).1 w (flag_rest_subset v l hw)
  have T := (flag_rest_geometry hd v hv1 hv2 l).2 z hz w hw
  have H : (2/S)^2 ≤ ‖x i-x j‖^2 := by
    have lhs : 2/S ≤ ‖x i-x j‖ := (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hsep i j hij)
    exact pow_le_pow_left₀ (by positivity) lhs 2
  have f := near_centre_same_cell (by linarith : 0 ≤ k) (by linarith : k<1)
    hrho ha0 ha1 hb0 hb1 (by linarith only [Z,sq_nonneg ‖z‖])
    (by linarith only [W,sq_nonneg ‖w‖]) T
    (hae ▸ (flag_full_geometry hd v hv1 hv2 l).1 (x i) Hx)
    (hbe ▸ (flag_full_geometry hd v hv1 hv2 l).1 (x j) Hy)
    (by simpa only [hae,hbe] using H)
  have near : ∃ c, S*‖x c‖ ≤ C := by
    have one {q : Fin n} (Hq : ‖x q‖^2 ≤ 1-(2/S)^2) : S*‖x q‖ ≤ C := by
      have h := mul_le_mul_of_nonneg_left Hq (sq_nonneg S)
      have he : S^2*(1-(2/S)^2)=S^2-4 := by field_simp; ring
      rw [he] at h
      have hx0 : 0 ≤ S*‖x q‖ := mul_nonneg hp.le (norm_nonneg _)
      by_contra! hb
      have hx' := mul_pos (sub_pos.mpr hb) (show 0<S*‖x q‖+C by linarith)
      nlinarith only [h,hx',hc2]
    exact f.elim (fun h=>⟨i,one (hae.symm ▸ h)⟩) (fun h=>⟨j,one (hbe.symm ▸ h)⟩)
  obtain ⟨c,hc⟩ := near
  have rbound (p : {i : Fin n // i≠c}) : 2-C ≤ S*‖x p.1‖ := by
    have hh := (hsep p.1 c p.2).trans (mul_le_mul_of_nonneg_left (norm_sub_le (x p.1) (x c)) hp.le)
    rw [mul_add] at hh
    linarith only [hh,hc]
  have shrink (p : {i : Fin n // i≠c}) : ∃ y∈convexHull ℝ (Set.range (cellGenerator v (label p.1))),
        S • x p.1 = (S-2) • v (label p.1)+ (2:ℝ) • y := by
    let L := label p.1
    obtain ⟨a,z,hz,ha0,ha1,hae⟩ := flag_point_mix hd v L (hlabel p.1)
    let b := 1-a
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : b ≤ 1 := by dsimp [b]; linarith
    have hh := (flag_rest_geometry hd v hv1 hv2 L).1 z hz
    have hvr : ‖v L‖^2=1 := by rw [←real_inner_self_eq_norm_sq]; exact hv1 L
    have hOut : ‖x p.1‖^2 ≤ 1-k*b*(2-b) := by
      rw [hae]
      exact (by simpa only [b,sub_sub_cancel] using outer_radial hb0 hb1 (v L) z hvr hh.1 hh.2)
    have hlow := pow_le_pow_left₀ hCL.le (rbound p) 2
    have hcmp : S^2-4*k*(S-1) ≤ (2-C)^2 := by nlinarith only [hc2,hrad]
    have B : b ≤ 2/S := by
      by_contra! H
      have hlt := mul_pos (sub_pos.mpr H) (show 0<2-b-2/S by linarith)
      have hh : (2/S)*(2-2/S)<b*(2-b) := by nlinarith only [hlt]
      have hIn : ‖x p.1‖^2 < 1-k*((2/S)*(2-2/S)) := by
        have hh' := mul_lt_mul_of_pos_left hh (show 0<k by linarith)
        nlinarith only [hOut,hh']
      have hp' := mul_lt_mul_of_pos_left hIn hpsq
      have hq' : S^2*(1-k*((2/S)*(2-2/S)))=S^2-4*k*(S-1) := by field_simp; ring
      rw [hq'] at hp'
      nlinarith only [hcmp,hlow,hp']
    let t := S*b/2
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := by
      have hb := (le_div_iff₀ hp).1 B
      dsimp [t]; nlinarith only [hb]
    let y := mix (1-t) (v L) z
    have hvL : v L∈convexHull ℝ (Set.range (cellGenerator v L)) := by
      apply subset_convexHull ℝ _
      exact ⟨∅,by simp [cellGenerator,generator]⟩
    have hy : y∈convexHull ℝ (Set.range (cellGenerator v L)) := by
      exact (convex_convexHull ℝ _) hvL (flag_rest_subset v L hz) (sub_nonneg.mpr ht1)
        (by linarith : 0 ≤ 1-(1-t)) (by ring)
    refine ⟨y,hy,?_⟩
    have eq1 : S*a=(S-2)+2*(1-t) := by dsimp [t,b]; ring
    have eq2 : S*(1-a)=2*(1-(1-t)) := by dsimp [t,b]; ring
    rw [hae]
    change S • mix a (v L) z = (S-2) • v L + (2:ℝ) • y
    dsimp only [y,mix]
    rw [smul_add,smul_smul,smul_smul,smul_add,smul_smul,smul_smul,eq1,eq2,add_smul]
    abel
  choose y hy hye using shrink
  have hsz : Fintype.card {i : Fin n // i≠c} = n-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n => i=c),Fintype.card_subtype_eq,Fintype.card_fin]
  obtain ⟨p,q,hpq,hpqL⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : {i : Fin n // i≠c} => label p.1)
    (by rw [hsz,Fintype.card_fin]; omega)
  have hup : 2 ≤ ‖S • x p.1-S • x q.1‖ := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact hsep p.1 q.1 (fun he=>hpq (Subtype.ext he))
  have hdif : S • x p.1-S • x q.1 = (2:ℝ) • (y p-y q) := by
    rw [hye p,hye q,←hpqL,smul_sub]
    abel
  rw [hdif,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hup
  have hunit : 1 ≤ ‖y p-y q‖ := by linarith
  have hmem : y q∈convexHull ℝ (Set.range (cellGenerator v (label p.1))) := hpqL.symm ▸ hy q
  have hpair := (flag_full_geometry hd v hv1 hv2 (label p.1)).2 _ (hy p) _ hmem hunit
  have outerNotZero (p : {i : Fin n // i≠c}) (hz : y p=0) : False := by
    have h := hye p
    rw [hz,smul_zero,add_zero] at h
    have hvr : ‖v (label p.1)‖=1 := by
      have hv := hv1 (label p.1)
      rw [real_inner_self_eq_norm_sq] at hv
      nlinarith only [hv,norm_nonneg (v (label p.1))]
    have ht := congrArg norm h
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ S-2),abs_of_pos hp,hvr,mul_one] at ht
    linarith only [ht,rbound p,hcmax]
  exact hpair.elim (fun h=>outerNotZero p h.1) (fun h=>outerNotZero q h.2)

#print axioms no_extra_centres_of_scale


noncomputable def gapB (k : ℝ) : ℝ := k^2/(Real.sqrt (4-3*k^2)+2-k^2)

noncomputable def sharpGap (d : ℕ) : ℝ :=
  min (gapB (gapK d)) (Real.sqrt (8/(1+gapK d))-2)

theorem gapB_nonneg {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 3/4) : 0 ≤ gapB k := by
  have hk : k^2 ≤ (3/4:ℝ)^2 := pow_le_pow_left₀ h0 h1 2
  have hh : 0<Real.sqrt (4-3*k^2)+2-k^2 := by linarith only [hk,Real.sqrt_nonneg (4-3*k^2)]
  unfold gapB
  exact div_nonneg (sq_nonneg k) hh.le

theorem gapB_polynomial {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 3/4) :
    (1-k^2)*(gapB k)^2+(4-2*k^2)*gapB k=k^2 := by
  have hK : k^2 ≤ (3/4:ℝ)^2 := pow_le_pow_left₀ h0 h1 2
  let A := Real.sqrt (4-3*k^2)
  have ha0 : 0 ≤ A := Real.sqrt_nonneg _
  have ha2 : A^2=4-3*k^2 := Real.sq_sqrt (by linarith only [hK])
  have hp : 0<A+2-k^2 := by linarith only [ha0,hK]
  have hB : gapB k*(A+2-k^2)=k^2 := (div_mul_cancel₀ _ hp.ne')
  have hd : (A-2+k^2)*(A+2-k^2)=(1-k^2)*k^2 := by nlinarith only [ha2]
  have hA : (1-k^2)*gapB k=A-2+k^2 := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc,hB,hd]
  calc
    (1-k^2)*(gapB k)^2+(4-2*k^2)*gapB k
        = ((1-k^2)*gapB k+(4-2*k^2))*gapB k := by ring
    _ = gapB k*(A+2-k^2) := by rw [hA]; ring
    _ = k^2 := hB

theorem sharpGap_conditions {d : ℕ} {S : ℝ} (hd : 2 ≤ d) (hS : 2 ≤ S)
    (h : S ≤ 2+sharpGap d) :
    S^2 ≤ 8/(1+gapK d) ∧ Real.sqrt (S^2-4) ≤ gapK d*(S-1) := by
  let k := gapK d
  have hkl : (1:ℝ)/2 ≤ k := (gapK_bounds hd).1
  have hk0 : 0 ≤ k := by linarith
  have hku : k ≤ 3/4 := (gapK_bounds hd).2
  have hsum : 0 ≤ 8/(1+k) := div_nonneg (by norm_num) (by linarith)
  have hcap : S ≤ Real.sqrt (8/(1+k)) := by
    have hh : sharpGap d ≤ Real.sqrt (8/(1+k))-2 := min_le_right _ _
    linarith only [h,hh]
  constructor
  · have H := pow_le_pow_left₀ (show 0 ≤ S by linarith) hcap 2
    simpa only [Real.sq_sqrt hsum] using H
  let e := S-2
  have he0 : 0 ≤ e := by dsimp [e]; linarith
  have he : e ≤ gapB k := by
    have hh : sharpGap d ≤ gapB k := min_le_left _ _
    dsimp [e]; linarith only [h,hh]
  have hk2 : k^2 ≤ (3/4:ℝ)^2 := pow_le_pow_left₀ hk0 hku 2
  have hkA : 0 ≤ 1-k^2 := by linarith only [hk2]
  have hkB : 0 ≤ 4-2*k^2 := by linarith only [hk2]
  have H1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 he 2) hkA
  have H2 := mul_le_mul_of_nonneg_left he hkB
  have hpol : (1-k^2)*e^2+(4-2*k^2)*e ≤ k^2 := by
    linarith only [gapB_polynomial hk0 hku,H1,H2]
  have hr : 0 ≤ k*(S-1) := mul_nonneg hk0 (by linarith)
  have hsq : 0 ≤ S^2-4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hS) (show 0 ≤ S+2 by linarith)]
  have hroot := Real.sq_sqrt hsq
  have hl := Real.sqrt_nonneg (S^2-4)
  have hSq : S^2-4 ≤ (k*(S-1))^2 := by
    dsimp [e] at hpol
    nlinarith only [hpol]
  by_contra! hh
  have z := mul_pos (sub_pos.mpr hh) (show 0<Real.sqrt (S^2-4)+k*(S-1) by linarith)
  nlinarith only [z,hSq,hroot]

theorem regular_simplex_sharp_gap_normalized {d n : ℕ} {S : ℝ}
    (hd : 2 ≤ d) (hn : d+2<n) (hS : 0 ≤ S)
    (v : Fin (d+1)→V) (x : Fin n→V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i≠j → ⟪v i,v j⟫_ℝ= -1/(d:ℝ))
    (hx : ∀ i, x i∈convexHull ℝ (Set.range v))
    (hs : ∀ i j, i≠j → 2 ≤ S*‖x i-x j‖) :
    2+sharpGap d<S := by
  have hS2 := (regular_simplex_normalized_centres hd (by omega : d+1<n) hS v x hv1 hv2 hx hs).1
  by_contra! he
  obtain ⟨hq,hr⟩ := sharpGap_conditions hd hS2 he
  exact no_extra_centres_of_scale hd hn hS2 hq hr v x hv1 hv2 hx hs

theorem regular_simplex_sharp_gap_centres {d n : ℕ} {r S : ℝ}
    (hd : 2 ≤ d) (hn : d+2<n) (hr : 0<r) (hS : 0 ≤ S)
    (v : Fin (d+1)→V) (p : Fin n→V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i≠j → ⟪v i,v j⟫_ℝ= -1/(d:ℝ))
    (hp : ∀ i, p i∈S • convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i≠j → 2*r ≤ ‖p i-p j‖) :
    (2+sharpGap d)*r<S := by
  classical
  choose x hxin hxe using fun i => Set.mem_smul_set.mp (hp i)
  have ht (i j : Fin n) (hij : i≠j) : 2 ≤ (S/r)*‖x i-x j‖ := by
    have h := hsep i j hij
    rw [← hxe i,← hxe j,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hS] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact h
  exact (lt_div_iff₀ hr).1
    (regular_simplex_sharp_gap_normalized hd hn (div_nonneg hS hr.le) v x hv1 hv2 hxin ht)

/-- Mixed already placed bodies, of arbitrary orientations, shapes and convexity.
Actual ball containment and pairwise interior disjointness enforce wall erosion. -/
theorem regular_simplex_sharp_gap_inball_packing {d n : ℕ} {a r : ℝ}
    (hd : 2 ≤ d) (hn : d+2<n) (hr : 0<r)
    (v : Fin (d+1)→EuclideanSpace ℝ (Fin d))
    (hv : P4SimplexWalls.Gram d v)
    (K : Fin n→Set (EuclideanSpace ℝ (Fin d))) (p : Fin n→EuclideanSpace ℝ (Fin d))
    (hin : ∀ i, Metric.closedBall (p i) r⊆K i)
    (hfit : ∀ i, K i⊆{z | ∀ j, ⟪-v j,z⟫_ℝ ≤ a})
    (hdis : ∀ i j, i≠j → Disjoint (interior (K i)) (interior (K j))) :
    1+2/(d:ℝ)+sharpGap d/(d:ℝ)<a/r := by
  have hdpN : 0<d := by omega
  have hdp : (0:ℝ)<d := by exact_mod_cast hdpN
  have hvnorm (j : Fin (d+1)) : ‖-v j‖=1 := by
    rw [norm_neg]
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (v j)]
  have hball (i : Fin n) : Metric.ball (p i) r⊆interior (K i) :=
    interior_maximal (Metric.ball_subset_closedBall.trans (hin i)) Metric.isOpen_ball
  have hsep (i j : Fin n) (hij : i≠j) : 2*r ≤ ‖p i-p j‖ := by
    rw [←dist_eq_norm]
    exact (P4PackingInballs.balls_disjoint_iff _ _ _).1 ((hdis i j hij).mono (hball i) (hball j))
  let i₀ : Fin n := ⟨0,by omega⟩
  let S := (d:ℝ)*(a-r)
  have he : S/(d:ℝ)=a-r := by dsimp only [S]; field_simp
  have hw (i : Fin n) (j : Fin (d+1)) : -⟪v j,p i⟫_ℝ ≤ S/(d:ℝ) := by
    have hx : p i+r • (-v j)∈Metric.closedBall (p i) r := by
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg hr.le,hvnorm,mul_one]
    have H : ⟪-v j,p i+r • (-v j)⟫_ℝ ≤ a := hfit i (hin i hx) j
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hvnorm] at H
    rw [he,←inner_neg_left]
    linarith only [H]
  have hS : 0 ≤ S := P4SimplexWalls.wall_scale_nonneg hdpN hv (p i₀) (hw i₀)
  have hp (i : Fin n) : p i∈S • convexHull ℝ (Set.range v) :=
    (P4SimplexWalls.euclidean_mem_nonneg_scaled_convexHull_iff_walls hdpN hv hS (p i)).2 (hw i)
  have H := regular_simplex_sharp_gap_centres hd hn hr hS v p hv.1 hv.2 hp hsep
  have H' : (2+sharpGap d)*r/(d:ℝ)<a-r :=
    (div_lt_iff₀ hdp).2 (by simpa only [S,mul_comm] using H)
  apply (lt_div_iff₀ hr).2
  have eq : (1+2/(d:ℝ)+sharpGap d/(d:ℝ))*r = r+(2+sharpGap d)*r/(d:ℝ) := by
    field_simp
    ring
  rw [eq]
  linarith only [H']

#print axioms gapB_polynomial
#print axioms sharpGap_conditions
#print axioms regular_simplex_sharp_gap_normalized
#print axioms regular_simplex_sharp_gap_centres
#print axioms regular_simplex_sharp_gap_inball_packing

end P4SharpExtra
