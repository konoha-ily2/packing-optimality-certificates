import p3_cyl8n_nonagon_spec_stage15v_1217_astra

/-! Positive common dilations preserve proper or reflected packing;
specialize the normalized nonagon theorem to PackLean's unit-edge prism. -/

namespace P3Cyl8NNonagonPhysical15v

open Set PackLean.Formal PackLean.NS5L P3Cyl8NNonagonSpec15v P3Cyl8NNonagonModel15v
open P3Cyl8NPlacement15p
open scoped Pointwise

noncomputable def scaleMotion (a : ℝ) (g : Motion) : Motion :=
  g.linearIsometryEquiv.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ E3 (a • g 0))

theorem scaleMotion_apply (a : ℝ) (g : Motion) (x : E3) :
    scaleMotion a g x=a • g 0+g.linearIsometryEquiv x := rfl

theorem scaleMotion_proper (a : ℝ) (g : Motion) (h : IsProper g) :
    IsProper (scaleMotion a g) := by
  have H : ((scaleMotion a g).linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) =
      (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
    ext x
    rfl
  unfold IsProper
  rw [H]
  exact h

theorem scaleMotion_smul (a : ℝ) (g : Motion) (x : E3) :
    scaleMotion a g (a • x)=a • g x := by
  rw [scaleMotion_apply,g.linearIsometryEquiv.map_smul,←smul_add]
  congr 1
  have hg := g.map_vsub x (0:E3)
  change g.linearIsometryEquiv (x-0)=g x-g 0 at hg
  rw [sub_zero] at hg
  rw [hg,add_sub_cancel]

theorem scaleMotion_image (a : ℝ) (g : Motion) (K : Set E3) :
    scaleMotion a g '' (a • K)=a • (g '' K) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [scaleMotion_smul]
    exact ⟨g x,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨a • x,⟨x,hx,rfl⟩,scaleMotion_smul a g x⟩

theorem fitsWith_smul {a : ℝ} (ha : a≠0) {G : Set Motion}
    (hG : ∀ g∈G, scaleMotion a g∈G)
    {K C : Set E3} {n : ℕ} {s : ℝ} (hf : FitsWith G K C n s) :
    FitsWith G (a • K) C n (a*s) := by
  obtain ⟨g,hg,hin,hdis⟩ := hf
  refine ⟨fun i=>scaleMotion a (g i),fun i=> hG _ (hg i),?_,?_⟩
  · intro i
    rw [scaleMotion_image,←smul_smul]
    exact Set.image_mono (hin i)
  · intro i j hij
    rw [scaleMotion_image,scaleMotion_image,interior_smul₀ ha,interior_smul₀ ha]
    apply Set.disjoint_left.2
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have hxy : y=x := (Homeomorph.smulOfNeZero a ha : E3 ≃ₜ E3).injective hyx
    exact Set.disjoint_left.mp (hdis i j hij) hx (hxy ▸ hy)

theorem fits_smul_iff {a : ℝ} (ha : a≠0) {K C : Set E3} {n : ℕ} {s : ℝ} :
    Fits (a • K) C n (a*s) ↔ Fits K C n s := by
  constructor
  · intro h
    have hs := fitsWith_smul (inv_ne_zero ha) (G:={g | IsProper g})
      (fun g hg => scaleMotion_proper _ _ hg) h
    rwa [smul_smul,inv_mul_cancel₀ ha,one_smul,←mul_assoc,inv_mul_cancel₀ ha,one_mul] at hs
  · exact fitsWith_smul ha (fun g hg => scaleMotion_proper _ _ hg)

theorem fitsRefl_smul_iff {a : ℝ} (ha : a≠0) {K C : Set E3} {n : ℕ} {s : ℝ} :
    FitsRefl (a • K) C n (a*s) ↔ FitsRefl K C n s := by
  constructor
  · intro h
    have hs := fitsWith_smul (inv_ne_zero ha) (G:=Set.univ) (by simp) h
    rwa [smul_smul,inv_mul_cancel₀ ha,one_smul,←mul_assoc,inv_mul_cancel₀ ha,one_mul] at hs
  · exact fitsWith_smul ha (by simp)

private theorem minEdge_of_scale {a : ℝ} (ha : 0 < a) {F G : ℝ → Prop}
    (hf : ∀ t, G (a*t) ↔ F t) {s : ℝ}
    (hs : IsLeast {t | 0 ≤ t ∧ F t} s) : IsLeast {t | 0 ≤ t ∧ G t} (a*s) := by
  refine ⟨⟨mul_nonneg ha.le hs.1.1,(hf s).2 hs.1.2⟩,?_⟩
  intro t ht
  change 0 ≤ t ∧ G t at ht
  have hEq : a*(t/a)=t := by rw [mul_comm,div_mul_cancel₀ _ ha.ne']
  have hFt : F (t/a) := (hf _).1 (by rw [hEq]; exact ht.2)
  have hle := mul_le_mul_of_nonneg_left (hs.2 ⟨div_nonneg ht.1 ha.le,hFt⟩) ha.le
  rwa [hEq] at hle

theorem physical_nonagon_minima :
    ∃ K, P3Cyl8NLower15r.PlanarLeast wallBase K ∧
      Cyl8Planar.kappa ≤ K ∧ K < 1763/1000 ∧
      ∀ L : ℝ, 0 < L → Cyl8Planar.regularWallW 9 ≤ L / inr 9 →
        L / inr 9 ≤ PackLean.TS1.cyl8LongThreshold 1 →
      IsMinEdge (prism 9 L) cube 2 (inr 9 * P3Cyl8NExact15u.edge (L / inr 9) K) ∧
      IsMinEdgeRefl (prism 9 L) cube 2 (inr 9 * P3Cyl8NExact15u.edge (L / inr 9) K) := by
  obtain ⟨K,hK,hlo,hhi,hN⟩ := normalized_nonagon_minima
  refine ⟨K,hK,hlo,hhi,?_⟩
  intro L hL hWL hT
  have hr : 0 < inr 9 := inr_pos (by norm_num)
  obtain ⟨hf,hfr⟩ := hN (L / inr 9) (div_pos hL hr) hWL hT
  rw [prism9_eq_smul_wallBase]
  exact ⟨minEdge_of_scale hr (fun _=> fits_smul_iff hr.ne') hf,
    minEdge_of_scale hr (fun _=> fitsRefl_smul_iff hr.ne') hfr⟩

#print axioms fits_smul_iff
#print axioms fitsRefl_smul_iff
#print axioms physical_nonagon_minima

end P3Cyl8NNonagonPhysical15v

