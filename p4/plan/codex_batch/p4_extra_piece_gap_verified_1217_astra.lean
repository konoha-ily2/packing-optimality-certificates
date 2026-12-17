import p4_near_central_1217_astra
import Mathlib.Analysis.Convex.Join

/-! LB1 5p: one more separated inball centre forces a quantitative excess
over the critical simplex size. No equality-orientation hypothesis. -/

namespace P4ExtraPieceGap
open scoped BigOperators InnerProductSpace Pointwise

theorem sharp_exceptional_mass {x0 xv y0 yv q : ℝ}
    (hx0 : 0 ≤ x0) (_hxv : 0 ≤ xv) (hy0 : 0 ≤ y0) (hyv : 0 ≤ yv)
    (hx : x0+xv ≤ 1) (hy : y0+yv ≤ 1) (hq : q < 1/2)
    (hm : 1-q ≤ x0*yv+xv*y0) : 1-q ≤ x0 ∨ 1-q ≤ y0 := by
  have hmax : x0*yv+xv*y0 ≤ max x0 xv := by
    have h0 := mul_le_mul_of_nonneg_right (le_max_left x0 xv) hyv
    have hv := mul_le_mul_of_nonneg_right (le_max_right x0 xv) hy0
    have hh := mul_le_mul_of_nonneg_left hy (hx0.trans (le_max_left x0 xv))
    nlinarith only [h0, hv, hh]
  rcases le_total xv x0 with h | h
  · exact Or.inl (hm.trans (by simpa only [max_eq_left h] using hmax))
  · have hlarge : 1-q ≤ xv := hm.trans (by simpa only [max_eq_right h] using hmax)
    have hb : x0 ≤ q := by linarith
    have hupper : x0*yv+xv*y0 ≤ x0+(1-2*x0)*y0 := by
      have ht := mul_le_mul_of_nonneg_left (show yv ≤ 1-y0 by linarith) hx0
      have hs := mul_le_mul_of_nonneg_right (show xv ≤ 1-x0 by linarith) hy0
      nlinarith only [ht,hs]
    right
    by_contra! H
    have ht := mul_lt_mul_of_pos_left H (show 0<1-2*x0 by linarith)
    have hs := mul_nonneg hx0 (show 0 ≤ 1-2*q by linarith)
    nlinarith only [ht,hs,hm,hupper]

section Core

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open P4NearCentral P4SimplexCentre P4SimplexCell P4SimplexPigeonhole

section Finite

variable [Fintype ι]

theorem sharper_central_same_cell {d e : ℝ} (hd : 2 ≤ d) (he : 0 ≤ e)
    (hqmax : 2*d^2*e/(2+e) < 1/2)
    (g : ι → V) (w z : ι → ℝ) {v : V} (hv : (0:V) ≠ v)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i)=1)
    (hz : ∀ i, 0 ≤ z i) (hz1 : (∑ i, z i)=1)
    (hG : ∀ i, ‖g i‖ ≤ 1)
    (hunit : ∀ i j, ‖g i-g j‖ ≤ 1)
    (hgap : ∀ i j, ¬ ((g i=0 ∧ g j=v) ∨ (g i=v ∧ g j=0)) →
      ‖g i-g j‖ ≤ 1-1/(2*d^2))
    (hsep : 2 ≤ (2+e)*‖(∑ i, w i • g i)-(∑ j, z j • g j)‖) :
    ‖(2+e) • (∑ i, w i • g i)‖ ≤ 2*d^2*e ∨
      ‖(2+e) • (∑ j, z j • g j)‖ ≤ 2*d^2*e := by
  let q := 2*d^2*e/(2+e)
  have hp : 0 < 2+e := by linarith
  have hlo := (div_le_iff₀ hp).2 (by simpa only [mul_comm (2+e)] using hsep)
  have hhi := distance_mixture_le_exceptional_mass g w z hv hw hw1 hz hz1 hunit hgap
  have heq : 1-(1-1/(2*d^2))=1/(2*d^2) := by ring
  rw [heq] at hhi
  have hm := exceptional_mass_required hd he hlo hhi
  have hmass := sharp_exceptional_mass
    (mass_nonneg g w 0 hw) (mass_nonneg g w v hw)
    (mass_nonneg g z 0 hz) (mass_nonneg g z v hz)
    (distinct_mass_le_one g w hv hw hw1) (distinct_mass_le_one g z hv hz hz1) hqmax hm
  have Q : (2+e)*q = 2*d^2*e := by
    dsimp [q]
    field_simp
  have one_side (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i,a i)=1)
      (hmass : 1-q ≤ mass g a 0) :
      ‖(2+e) • (∑ i,a i • g i)‖ ≤ 2*d^2*e := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← Q]
    have h := norm_mixture_le_one_sub_zero_mass g a ha hsum hG
    exact mul_le_mul_of_nonneg_left (by linarith only [h,hmass]) hp.le
  exact hmass.elim (fun h => Or.inl (one_side w hw hw1 h))
    (fun h => Or.inr (one_side z hz hz1 h))

theorem sharper_central {d n : ℕ} {e : ℝ} (hd : 2 ≤ d) (he : 0 ≤ e) (hn : d+1 < n)
    (hqmax : 2*(d:ℝ)^2*e/(2+e) < 1/2)
    (v : Fin (d+1) → V) (x : Fin n → V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d:ℝ))
    (hx : ∀ i, x i ∈ convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2 ≤ (2+e)*‖x i-x j‖) :
    ∃ c, ‖(2+e) • x c‖ ≤ 2*(d:ℝ)^2*e := by
  classical
  choose cell w h0 h1 hw using fun i => hull_point_has_cell_weights v (hx i)
  obtain ⟨k,l,hkl,hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simpa using hn)
  let c := cell k
  let a := cellGenerator v c
  have hv : (0:V) ≠ v c := by
    intro H
    have h := hv1 c
    rw [← H, inner_zero_left] at h
    norm_num at h
  have hk : (∑ i, w k i • a i) = x k := hw k
  have hl : (∑ i, w l i • a i) = x l := by simpa only [a,c,hcell] using hw l
  have hsep' := hsep k l hkl
  rw [←hk,←hl] at hsep'
  have hA (i : Finset (Fin (d+1))) : ‖a i‖ ≤ 1 :=
    (generator_cell_norm hd v hv1 hv2 (show c ∈ insert c i from Finset.mem_insert_self _ _)).1
  have hB (i j : Finset (Fin (d+1))) : ‖a i-a j‖ ≤ 1 :=
    (generator_cell_geometry hd v hv1 hv2
      (show c ∈ insert c i from Finset.mem_insert_self _ _)
      (show c ∈ insert c j from Finset.mem_insert_self _ _)).1
  have hg (i j : Finset (Fin (d+1)))
      (h : ¬ ((a i=0 ∧ a j=v c) ∨ (a i=v c ∧ a j=0))) :
      ‖a i-a j‖ ≤ 1-1/(2*(d:ℝ)^2) := regular_cell_distance_gap hd v hv1 hv2 c i j h
  have H := sharper_central_same_cell (by exact_mod_cast hd) he hqmax a (w k) (w l)
    hv (h0 k) (h1 k) (h0 l) (h1 l) hA hB hg hsep'
  rw [hk,hl] at H
  exact H.elim (fun h => ⟨k,h⟩) (fun h => ⟨l,h⟩)

end Finite

theorem hull_diameter_le_one (g : ι → V) (hG : ∀ i j, ‖g i-g j‖≤1)
    {x y : V} (hx : x ∈ convexHull ℝ (Set.range g))
    (hy : y ∈ convexHull ℝ (Set.range g)) : ‖x-y‖ ≤ 1 := by
  have ha (i : ι) : convexHull ℝ (Set.range g) ⊆ Metric.closedBall (g i) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hG j i
  have hb : convexHull ℝ (Set.range g) ⊆ Metric.closedBall y 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm _ y] using ha i hy
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hb hx

/-- A radial constraint puts a convex-hull point in a homothetic smaller
cell about the unit anchor. This keeps the diameter bound without doubling it. -/
theorem hull_shrinks_to_anchor (g : ι → V) {v x : V} {S : ℝ}
    (hv : v ∈ Set.range g) (hv1 : ‖v‖ = 1) (hS : 2 ≤ S)
    (hOther : ∀ i, g i ≠ v → ‖g i‖ ≤ 5/7)
    (hx : x ∈ convexHull ℝ (Set.range g)) (hRad : S-1/2 ≤ S*‖x‖) :
    ∃ y ∈ convexHull ℝ (Set.range g),
       x=(1-7/(4*S)) • v + (7/(4*S)) • y := by
  let R : Set V := Set.range g \ {v}
  let σ : ℝ := 7/(4*S)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hvC := subset_convexHull ℝ (Set.range g) hv
  by_cases hR : R.Nonempty
  · have hRsub : Set.range g ⊆ insert v R := by
      intro z hz
      by_cases h : z=v
      · exact Set.mem_insert_iff.mpr (Or.inl h)
      · exact Set.mem_insert_of_mem _ ⟨hz,h⟩
    have hx' := convexHull_mono hRsub hx
    rw [convexHull_insert hR] at hx'
    rcases mem_convexJoin.mp hx' with ⟨p, hp, z, hz, α, β, hα, hβ, hsum, hrepr⟩
    have hpv := Set.mem_singleton_iff.mp hp
    subst p
    have hzB : convexHull ℝ R ⊆ Metric.closedBall (0 : V) (5/7) := by
      apply convexHull_min _ (convex_closedBall _ _)
      rintro _ ⟨⟨i,rfl⟩, hi⟩
      simpa [Metric.mem_closedBall,dist_zero_right] using hOther i hi
    have hzn : ‖z‖ ≤ 5/7 := by simpa [Metric.mem_closedBall,dist_zero_right] using hzB hz
    have hsub : R ⊆ Set.range g := fun _ h => h.1
    have hzC : z ∈ convexHull ℝ (Set.range g) := convexHull_mono hsub hz
    have hnx : ‖x‖ ≤ 1-(2/7)*β := by
      rw [← hrepr]
      have h := norm_add_le (α • v) (β • z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hα, abs_of_nonneg hβ,hv1] at h
      nlinarith only [h, mul_le_mul_of_nonneg_left hzn hβ, hsum]
    have hβmax : β ≤ σ := by
      dsimp [σ]
      apply (le_div_iff₀ (by positivity : 0 < 4*S)).2
      have hh := mul_le_mul_of_nonneg_left hnx (by linarith : 0 ≤ S)
      nlinarith only [hh,hRad]
    have hβratio : β/σ ≤ 1 := (div_le_one hσ).2 hβmax
    let y := (1-β/σ) • v + (β/σ) • z
    refine ⟨y, (convex_convexHull ℝ _ ) hvC hzC
      (by linarith) (div_nonneg hβ hσ.le) (by ring), ?_⟩
    change x=(1-σ) • v + σ • y
    have hmul : σ*(β/σ)=β := by field_simp
    have hc : σ*(1-β/σ)=σ-β := by rw [mul_sub,mul_one,hmul]
    have hcoeff : (1-σ)+(σ-β)=α := by linarith
    rw [← hrepr]
    dsimp only [y]
    rw [smul_add, smul_smul, smul_smul, hmul, hc, ← add_assoc, ← add_smul, hcoeff]
  · have hOnly : Set.range g ⊆ {v} := by
      intro z hz
      by_cases he : z=v
      · exact he
      · exact (hR ⟨z,hz,he⟩).elim
    have hEq : x=v := by simpa [convexHull_singleton] using convexHull_mono hOnly hx
    exact ⟨v,hvC,by rw [hEq, ← add_smul]; simp⟩

theorem capacity_of_near_central_cell_cover {m n : ℕ} {S : ℝ} (hS : 2 ≤ S)
    (g : Fin m → ι → V) (a : Fin m → V) (x : Fin n → V) (c : Fin n)
    (ha : ∀ j, a j ∈ Set.range (g j)) (ha1 : ∀ j, ‖a j‖=1)
    (hG : ∀ j i k, ‖g j i-g j k‖≤1)
    (ho : ∀ j i, g j i ≠ a j → ‖g j i‖≤5/7)
    (hCover : ∀ i, ∃ j, x i ∈ convexHull ℝ (Set.range (g j)))
    (hsep : ∀ i j, i ≠ j → 2 ≤ S * ‖x i-x j‖)
    (hc : S-2+S*‖x c‖ ≤ 1/2) : n ≤ m+1 := by
  classical
  have hSpos : 0 < S := by linarith
  have hNear (i : {i : Fin n // i ≠ c}) : ∃ j, ∃ y ∈ convexHull ℝ (Set.range (g j)),
      x i.1 = (1-7/(4*S)) • a j + (7/(4*S)) • y := by
    obtain ⟨j,hj⟩ := hCover i.1
    have htri := (hsep i.1 c i.2).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le (x i.1) (x c)) hSpos.le)
    rw [mul_add] at htri
    have hrad : S-1/2 ≤ S*‖x i.1‖ := by linarith only [htri,hc]
    obtain ⟨y,hy,hxy⟩ := hull_shrinks_to_anchor (g j) (ha j) (ha1 j) hS (ho j) hj hrad
    exact ⟨j,y,hy,hxy⟩
  choose tag y hy he using hNear
  have hinj : Function.Injective tag := by
    intro i j ht
    by_contra hn
    have hj : y j ∈ convexHull ℝ (Set.range (g (tag i))) := ht.symm ▸ hy j
    have hd := hull_diameter_le_one (g (tag i)) (hG (tag i)) (hy i) hj
    have hdif : x i.1-x j.1 = (7/(4*S)) • (y i-y j) := by
      rw [he i, he j, ← ht, smul_sub]
      abel
    have hbound := hsep i.1 j.1 (fun h => hn (Subtype.ext h))
    have hcoef : S*(7/(4*S)) = 7/4 := by field_simp
    have hp : 0 ≤ 7/(4*S) := by positivity
    rw [hdif, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, ← mul_assoc, hcoef] at hbound
    linarith only [hd,hbound]
  have hsize : Fintype.card {i : Fin n // i ≠ c} = n-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n => i=c),
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hle : n-1 ≤ m := by
    simpa only [hsize, Fintype.card_fin] using Fintype.card_le_of_injective tag hinj
  omega

/-- The norm bound of a nonanchor generator in a regular flag cell. -/
theorem regular_generator_norm_le_five_sevenths
    {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d : ℝ))
    {A : Finset (Fin (d+1))} {i : Fin (d+1)} (hi : i ∈ A)
    (hn : generator v A ≠ v i) : ‖generator v A‖ ≤ 5/7 := by
  classical
  have hA : A ≠ {i} := by
    intro h
    exact hn (by simp [h, generator])
  have hs : ({i} : Finset (Fin (d+1))) ⊂ A :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi, Ne.symm hA⟩
  have hc : 1 < A.card := by simpa using Finset.card_lt_card hs
  have hcR : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 2 ≤ A.card by omega)
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith only [hdR]
  have hdiv : ((d+1 : ℝ)/(A.card : ℝ)) ≤ (d+1 : ℝ)/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hcR
  have hsq : ‖generator v A‖ ^ 2 ≤ (1:ℝ)/2 := by
    rw [generator_normsq hd v hv1 hv2 ⟨i,hi⟩]
    apply (div_le_iff₀ hdp).2
    linarith only [hdiv]
  by_contra! hgt
  nlinarith only [hsq, hgt, sq_nonneg (‖generator v A‖-5/7)]

/-- Strict lower bound on the centre-simplex scale divided by the inball radius. -/
theorem regular_simplex_extra_piece_normalized {d n : ℕ} {S : ℝ}
    (hd : 2 ≤ d) (hn : d+2 < n) (hS : 0 ≤ S)
    (v : Fin (d+1) → V) (x : Fin n → V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d : ℝ))
    (hx : ∀ i, x i ∈ convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2 ≤ S*‖x i-x j‖) :
    2+1/(2*(1+2*(d:ℝ)^2)) < S := by
  classical
  have h₂ : 2 ≤ S :=
    (regular_simplex_normalized_centres hd (by omega : d+1 < n) hS v x hv1 hv2 hx hsep).1
  by_contra! H
  let e := S-2
  have hscale : S=2+e := by dsimp [e]; ring
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hb : e ≤ 1/(2*(1+2*(d:ℝ)^2)) := by linarith only [H,hscale]
  have hp : 0 < 2*(1+2*(d:ℝ)^2) := by positivity
  have hcaux := (le_div_iff₀ hp).1 hb
  have hct : e+2*(d:ℝ)^2*e ≤ 1/2 := by nlinarith only [hcaux]
  have hq : 2*(d:ℝ)^2*e/(2+e) < 1/2 := by
    apply (div_lt_iff₀ (by linarith : 0 < 2+e)).2
    nlinarith only [hct,he]
  obtain ⟨c,hc⟩ := sharper_central hd he (by omega : d+1<n)
    hq v x hv1 hv2 hx (by simpa only [← hscale] using hsep)
  rw [← hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hS] at hc
  have hnorm (j : Fin (d+1)) : ‖v j‖=1 := by
    have ht := hv1 j
    rw [real_inner_self_eq_norm_sq] at ht
    nlinarith only [ht,norm_nonneg (v j)]
  have hA (j : Fin (d+1)) : v j ∈ Set.range (cellGenerator v j) := by
    refine ⟨∅, ?_⟩
    simp [cellGenerator, generator]
  have hG (j : Fin (d+1)) (A B : Finset (Fin (d+1))) :
      ‖cellGenerator v j A-cellGenerator v j B‖≤1 :=
    (generator_cell_geometry hd v hv1 hv2 (Finset.mem_insert_self j A)
      (Finset.mem_insert_self j B)).1
  have ho (j : Fin (d+1)) (A : Finset (Fin (d+1)))
      (h : cellGenerator v j A ≠ v j) : ‖cellGenerator v j A‖≤5/7 :=
    regular_generator_norm_le_five_sevenths hd v hv1 hv2 (Finset.mem_insert_self j A) h
  have hCover (i : Fin n) : ∃ j, x i ∈ convexHull ℝ (Set.range (cellGenerator v j)) := by
    obtain ⟨j,w,hw,hw1,hi⟩ := hull_point_has_cell_weights v (hx i)
    refine ⟨j, ?_⟩
    rw [← hi]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hw k) hw1
      (fun k _ => subset_convexHull ℝ _ ⟨k,rfl⟩)
  have hs : S-2+S*‖x c‖≤1/2 := by linarith only [hscale,hct,hc]
  have hcap := capacity_of_near_central_cell_cover h₂ (cellGenerator v) v x c
    hA hnorm hG ho hCover hsep hs
  omega

/-- Physical units: the conclusion remains strict for arbitrary inball radius. -/
theorem regular_simplex_extra_piece_centres {d n : ℕ} {r S : ℝ}
    (hd : 2 ≤ d) (hn : d+2 < n) (hr : 0 < r) (hS : 0 ≤ S)
    (v : Fin (d+1) → V) (p : Fin n → V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d:ℝ))
    (hp : ∀ i, p i ∈ S • convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2*r ≤ ‖p i-p j‖) :
    (2+1/(2*(1+2*(d:ℝ)^2)))*r < S := by
  classical
  choose x hxin hxe using fun i => Set.mem_smul_set.mp (hp i)
  have ht (i j : Fin n) (hij : i ≠ j) : 2 ≤ (S/r)*‖x i-x j‖ := by
    have h := hsep i j hij
    rw [← hxe i,← hxe j,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hS] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact h
  exact (lt_div_iff₀ hr).1
    (regular_simplex_extra_piece_normalized hd hn (div_nonneg hS hr.le) v x hv1 hv2 hxin ht)


end Core

#print axioms sharp_exceptional_mass
#print axioms sharper_central_same_cell
#print axioms sharper_central
#print axioms hull_diameter_le_one
#print axioms hull_shrinks_to_anchor

#print axioms capacity_of_near_central_cell_cover
#print axioms regular_generator_norm_le_five_sevenths
#print axioms regular_simplex_extra_piece_normalized
#print axioms regular_simplex_extra_piece_centres

end P4ExtraPieceGap
