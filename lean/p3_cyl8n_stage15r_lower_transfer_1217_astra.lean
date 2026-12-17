import p3_cyl8n_stage15p_full_origin_1217_astra
import PackLean.TS1.Cyl8Fourth

/-! CYL8N §8.4 lower bounds: transfer the height-K centre theorem to
shorter prisms by dilation and base restriction, and to taller prisms by
concentric height restriction. All placements are arbitrary affine
isometries, independently including reflections. -/
namespace P3Cyl8NLower15r

open Set
open scoped Pointwise
open P3Cyl8NSupport15c P3Cyl8NSide15i P3Cyl8NPlacement15p
open P3Cyl8NMotion15c P3Cyl8NPlacementFull

noncomputable def FitsAt (L R : ℝ) (P : Set E2) (g : E3 ≃ᵃⁱ[ℝ] E3) : Prop :=
  ∀ z∈UprightPrism L P, ∀ i : Fin 3, |g z i|≤R

noncomputable def FitsTwoAt (L R : ℝ) (P : Set E2) : Prop :=
  ∃ g₁ g₂ : E3 ≃ᵃⁱ[ℝ] E3, FitsAt L R P g₁ ∧ FitsAt L R P g₂ ∧
    Disjoint (interior (g₁ '' UprightPrism L P)) (interior (g₂ '' UprightPrism L P))

noncomputable def PlanarLeast (P : Set E2) (K : ℝ) : Prop :=
  IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase (P3Cyl8NPlanar15l.encode '' P) f.val) k} K

theorem upright_mem {P : Set E2} {L : ℝ} {q : E2} {t : ℝ} (hq : q∈P) (ht : |t|≤L/2) :
    horizontal q+t • vertical ∈ UprightPrism L P :=
  ⟨(q,t),⟨hq,abs_le.mp ht⟩,rfl⟩

theorem uprights_mono {P : Set E2} {K L : ℝ} (hKL : K≤L) :
    UprightPrism K P ⊆ UprightPrism L P := by
  rintro _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
  exact upright_mem hq ((abs_le.mpr ht).trans (by linarith only [hKL]))

private theorem vertical_norm : ‖vertical‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (0:ℝ)^2+0^2+1^2=1^2
  norm_num

private theorem vertical_orthogonal (q : E2) : inner ℝ vertical (horizontal q)=0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]
  change (0:ℝ)*q 0+0*q 1+1*0=0
  norm_num

/-- Concentric cropping to height K, including the equality L=K. -/
theorem tall_origin_interior {P : Set E2} {K L R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hKL : K≤L) (hR : R<K)
    (g : E3 ≃ᵃⁱ[ℝ] E3) (hFit : FitsAt L R P g) : 0∈interior (g '' UprightPrism L P) := by
  have hsub : UprightPrism K P ⊆ UprightPrism L P := uprights_mono hKL
  have hfitK (w : E2) (hw : w∈P) (t : ℝ) (ht : |t|≤K/2) (i : Fin 3) :=
    hFit _ (hsub (upright_mem hw ht)) i
  exact interior_mono (image_mono hsub)
    ((origin_affine_of_least_fitsFamily hP hBall hC hClosed hK hKlo hKhi hR.le g hfitK).2 (Or.inl hR))

/-- A shorter fitted prism: enlarge about the cube origin by K/L,
then restrict its enlarged base back to P. The resulting core is
a true height-K affine image of P, wholly inside the enlarged prism. -/
theorem short_origin_interior {P : Set E2} {K L R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hL : 0<L) (hLK : L≤K) (hR : R<L)
    (g : E3 ≃ᵃⁱ[ℝ] E3) (hFit : FitsAt L R P g) : 0∈interior (g '' UprightPrism L P) := by
  have hKpos : 0<K := hL.trans_le hLK
  let scl : ℝ := K/L
  let β : ℝ := L/K
  have hsc : 0<scl := div_pos hKpos hL
  have hβ : 0<β := div_pos hL hKpos
  have hβle : β≤1 := (div_le_one hKpos).2 hLK
  have hscL : scl*L=K := div_mul_cancel₀ _ hL.ne'
  have hβK : β*K=L := div_mul_cancel₀ _ hKpos.ne'
  have hscβ : scl*β=1 := by dsimp only [scl,β]; field_simp
  have hβsc : β*scl=1 := by rwa [mul_comm]
  have hR' : scl*R<K := by rw [←hscL]; exact mul_lt_mul_of_pos_left hR hsc
  let U := g.linearIsometryEquiv
  let B := U.toLinearIsometry.comp horizontal
  let a := U vertical
  let c := scl • g 0
  have ha : ‖a‖=1 := by dsimp only [a]; rw [U.norm_map,vertical_norm]
  have hO (q : E2) : inner ℝ a (B q)=0 := by
    change inner ℝ (U vertical) (U (horizontal q))=0
    rw [U.inner_map_map,vertical_orthogonal]
  have hZero : (0:E2)∈P := hBall _ (by simp)
  have hBase (q : E2) (hq : q∈P) : β • q∈P := by
    have hi : β∈Icc (0:ℝ) 1 := ⟨hβ.le,hβle⟩
    exact hC.smul_mem_of_zero_mem hZero hq hi
  have hAX (t : ℝ) (ht : |t|≤K/2) : |β*t|≤L/2 := by
    rw [abs_mul,abs_of_pos hβ,←hβK]
    nlinarith only [mul_le_mul_of_nonneg_left ht hβ.le]
  have hpt (q : E2) (t : ℝ) :
      scl • g (horizontal (β • q)+(β*t) • vertical)=c+(B q+t • a) := by
    rw [affine_upright_apply,smul_add,smul_add,map_smul,U.map_smul,smul_smul,smul_smul,
      hscβ,one_smul,←mul_assoc,hscβ,one_mul]
    rfl
  have hfitK (q : E2) (hq : q∈P) (t : ℝ) (ht : |t|≤K/2) (i : Fin 3) :
      |(c+B q+t • a) i| ≤ scl*R := by
    rw [add_assoc,←hpt]
    change |scl*g (horizontal (β • q)+(β*t) • vertical) i| ≤ scl*R
    rw [abs_mul,abs_of_pos hsc]
    exact mul_le_mul_of_nonneg_left (hFit _ (upright_mem (hBase q hq) (hAX t ht)) i) hsc.le
  have hh := P3Cyl8NPlanar15l.all_frames_of_least_fitsFamily hP hBall hK
  have hCore : 0∈interior (PlacedPrism K P a c B) :=
    (origin_orthogonal_placement_1763 hP hBall hC hClosed (fun Q => (hh Q).1)
      (fun Q => (hh Q).2) hKlo hKhi hR'.le a c ha B hO hfitK).2 (Or.inl hR')
  let D : E3 → E3 := fun x => scl • x
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hOpen : IsOpen (D ⁻¹' interior (PlacedPrism K P a c B)) :=
    isOpen_interior.preimage hD
  have hSub : D ⁻¹' interior (PlacedPrism K P a c B) ⊆ g '' UprightPrism L P := by
    intro z hz
    have hz' : D z ∈ PlacedPrism K P a c B := interior_subset hz
    obtain ⟨⟨q,t⟩,⟨hq,ht⟩,hEq⟩ := hz'
    refine ⟨_,upright_mem (hBase q hq) (hAX _ (abs_le.mpr ht)),?_⟩
    have hg : scl • g (horizontal (β • q)+(β*t) • vertical)=scl • z := (hpt q t).trans hEq
    have hh' := congrArg (fun w : E3 => β • w) hg
    simpa only [smul_smul,hβsc,one_smul] using hh'
  apply interior_maximal hSub hOpen
  simpa only [mem_preimage,D,smul_zero] using hCore

/-- Two disjoint interiors force the lower edge bound 2 min(L,K).
The lower bound itself does not require the one-copy square threshold W. -/
theorem two_copy_lower_min {P : Set E2} {K L R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hL : 0<L)
    (hFit : FitsTwoAt L R P) : min L K≤R := by
  by_contra! hR
  obtain ⟨g₁,g₂,h₁,h₂,hd⟩ := hFit
  have hi (g : E3 ≃ᵃⁱ[ℝ] E3) (hf : FitsAt L R P g) :
      0∈interior (g '' UprightPrism L P) := by
    rcases le_total L K with h | h
    · have hs : R<L := by simpa only [min_eq_left h] using hR
      exact short_origin_interior hP hBall hC hClosed hK hKlo hKhi hL h hs g hf
    · have hs : R<K := by simpa only [min_eq_right h] using hR
      exact tall_origin_interior hP hBall hC hClosed hK hKlo hKhi h hs g hf
  exact Set.disjoint_left.mp hd (hi _ h₁) (hi _ h₂)

/-- A positive-height fitted prism forces a positive cube half-side. -/
theorem halfside_pos {P : Set E2} {L R : ℝ} (hZero : (0:E2)∈P) (hL : 0<L)
    (g : E3 ≃ᵃⁱ[ℝ] E3) (hFit : FitsAt L R P g) : 0<R := by
  by_contra! hR
  have hAll (x : E3) (hx : x∈UprightPrism L P) : g x=0 := by
    ext i
    change g x i=0
    exact abs_nonpos_iff.mp ((hFit x hx i).trans hR)
  have h0 := hAll _ (upright_mem hZero (by simp; linarith only [hL] : |(0:ℝ)|≤L/2))
  have h1 := hAll _ (upright_mem hZero (le_of_eq (abs_of_nonneg (by linarith only [hL] : 0≤L/2))))
  have hEq := g.injective (h0.trans h1.symm)
  have hh := congrArg (fun x : E3 => x 2) hEq
  change (0:ℝ)+0*1=0+(L/2)*1 at hh
  linarith only [hh,hL]

/-- The length lower bound is the existing width theorem, applied after
identifying the upright core with the ordinary unit-disc cylinder. -/
theorem single_copy_lower_length {P : Set E2} {L R : ℝ}
    (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hL : 0<L) (hT : L≤PackLean.TS1.cyl8LongThreshold 1)
    (g : E3 ≃ᵃⁱ[ℝ] E3) (hFit : FitsAt L R P g) : L≤2*R := by
  have hR := halfside_pos (hBall 0 (by simp)) hL g hFit
  have hCyl (x : E3) (hN : x 0^2+x 1^2≤(1:ℝ)^2) (hAx : |x 2|≤L/2) :
      x∈UprightPrism L P := by
    let q : E2 := WithLp.toLp 2 ![x 0,x 1]
    have hn : ‖q‖≤1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      exact hN
    refine ⟨(q,x 2),⟨hBall _ hn,abs_le.mp hAx⟩,?_⟩
    ext i
    fin_cases i
    · change x 0+x 2*0=x 0
      ring
    · change x 1+x 2*0=x 1
      ring
    · change 0+x 2*1=x 2
      ring
  have hCube : g '' UprightPrism L P ⊆ (2*R) • PackLean.Formal.cube := by
    rintro _ ⟨x,hx,rfl⟩
    apply PackLean.NS5L.mem_smul_cube (by positivity : 0<2*R)
    intro i
    convert hFit x hx i using 1; ring
  exact PackLean.TS1.cyl8_single_forces_length one_pos hL.le hT (by positivity) hCyl g hCube

/-- Combined lower bound across all regimes through the length threshold. -/
theorem two_copy_lower_regimes {P : Set E2} {K L R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hL : 0<L)
    (hT : L≤PackLean.TS1.cyl8LongThreshold 1) (hFit : FitsTwoAt L R P) :
    max (2*min L K) L≤2*R := by
  apply max_le
  · exact mul_le_mul_of_nonneg_left
      (two_copy_lower_min hP hBall hC hClosed hK hKlo hKhi hL hFit) (by norm_num)
  · obtain ⟨g,_,hg,_,_⟩ := hFit
    exact single_copy_lower_length hBall hL hT g hg

#print axioms uprights_mono
#print axioms tall_origin_interior
#print axioms short_origin_interior
#print axioms two_copy_lower_min
#print axioms halfside_pos
#print axioms single_copy_lower_length
#print axioms two_copy_lower_regimes

end P3Cyl8NLower15r
