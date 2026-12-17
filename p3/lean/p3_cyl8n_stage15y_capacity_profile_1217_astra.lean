import p3_cyl8n_stage15u_minima_1217_astra
import p3_cyl8n_stage15s_capacity_upper_1217_astra
import p3_cyl8n_stage15x_short_capacity_1217_astra
import p3_cyl8n_stage15w_critical_upper_1217_astra

/-! CYL8N §8.4 stage 15y: exact capacity in the same coordinates and at the
same edge as the two-copy minimality theorem. Arrangements attaining the
bound use proper motions, and the exclusion allows reflections. -/

namespace P3Cyl8NProfile15y

open Set PackLean.Formal PackLean.TS1
open P3Cyl8NSupport15c P3Cyl8NPlacement15p P3Cyl8NLower15r
open P3Cyl8NUpper15m P3Cyl8NExact15u P3Cyl8NCapacity15s

local notation "encode" => P3Cyl8NPlanar15l.encode

/-- A matching proper placement plus an upper bound under arbitrary motions
give both exact capacity statements, since deletion preserves feasibility. -/
theorem exact_count_of_upper {P C : Set E3} {s : ℝ} {M n : ℕ}
    (hAttain : Fits P C M s) (hUpper : FitsRefl P C n s → n≤M) :
    (Fits P C n s ↔ n≤M) ∧ (FitsRefl P C n s ↔ n≤M) :=
  ⟨⟨fun h => hUpper h.fitsRefl,fun h => FitsWith.of_le h hAttain⟩,
    ⟨hUpper,fun h => Fits.fitsRefl (FitsWith.of_le h hAttain)⟩⟩

theorem middle_capacity_exact {P : Set E2} {K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hKL : K<L) (hL : L≤2*K) :
    (Fits (UprightPrism L P) cube n (2*K) ↔ n≤2) ∧
      (FitsRefl (UprightPrism L P) cube n (2*K) ↔ n≤2) := by
  apply exact_count_of_upper
  · rw [upright_eq]
    exact columns_fit_at_two_K (by linarith only [hKlo]) hL (pairFits_iff_fitsFamily.mpr hK.1)
  · exact middle_capacity_upper hP hBall hC hClosed hK hKlo hKhi hKL

theorem final_capacity_exact {P : Set E2} {K L : ℝ} {n : ℕ}
    (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) (hK : PlanarLeast P K)
    (hKlo : 1≤K) (hL : 2*K≤L) (hT : L≤cyl8LongThreshold 1) :
    (Fits (UprightPrism L P) cube n L ↔ n≤2) ∧
      (FitsRefl (UprightPrism L P) cube n L ↔ n≤2) := by
  apply exact_count_of_upper
  · rw [upright_eq]
    exact columns_fit_at_L (by linarith only [hKlo,hL]) hL (pairFits_iff_fitsFamily.mpr hK.1)
  · exact final_capacity_upper hBall (by linarith only [hKlo,hL]) hT

theorem short_capacity_exact_of_upper {P : Set E2} {W L : ℝ} {n : ℕ}
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hL : 0<L) (hWL : W≤L)
    (hUpper : FitsRefl (UprightPrism L P) cube n (2*L) → n≤2) :
    (Fits (UprightPrism L P) cube n (2*L) ↔ n≤2) ∧
      (FitsRefl (UprightPrism L P) cube n (2*L) ↔ n≤2) := by
  apply exact_count_of_upper _ hUpper
  rw [upright_eq]
  exact stack_fits_at_two_L hL hWL hW.1

theorem critical_capacity_exact_of_upper {P : Set E2} {K : ℝ} {n : ℕ}
    (hK : PlanarLeast P K) (hKpos : 0<K)
    (hUpper : FitsRefl (UprightPrism K P) cube n (2*K) → n≤4) :
    (Fits (UprightPrism K P) cube n (2*K) ↔ n≤4) ∧
      (FitsRefl (UprightPrism K P) cube n (2*K) ↔ n≤4) := by
  apply exact_count_of_upper _ hUpper
  rw [upright_eq]
  exact four_fit_at_K hKpos (pairFits_iff_fitsFamily.mpr hK.1)

theorem short_capacity_exact {P : Set E2} {W K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hL : 0<L) (hWL : W≤L) (hLK : L<K) :
    (Fits (UprightPrism L P) cube n (2*L) ↔ n≤2) ∧
      (FitsRefl (UprightPrism L P) cube n (2*L) ↔ n≤2) :=
  short_capacity_exact_of_upper hW hL hWL
    (P3Cyl8NShortCapacity15x.short_capacity_upper hP hBall hC hClosed hK hKlo hKhi hL hLK)

noncomputable def count (L K : ℝ) : ℕ := if L=K then 4 else 2

/-- Exact capacity at the canonical optimal edge.  This assembly lemma
receives the short and critical upper bounds separately. -/
theorem capacity_profile_of_short_and_critical {P : Set E2} {W K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hL : 0<L) (hWL : W≤L) (hT : L≤cyl8LongThreshold 1)
    (hShort : L<K → FitsRefl (UprightPrism L P) cube n (2*L) → n≤2)
    (hCritical : L=K → FitsRefl (UprightPrism K P) cube n (2*K) → n≤4) :
    (Fits (UprightPrism L P) cube n (edge L K) ↔ n≤count L K) ∧
      (FitsRefl (UprightPrism L P) cube n (edge L K) ↔ n≤count L K) := by
  rcases lt_trichotomy L K with h | h | h
  · rw [edge_short hL.le h.le, count, ite_eq_right h.ne]
    exact short_capacity_exact_of_upper hW hL hWL (hShort h)
  · subst L
    rw [edge_short hL.le le_rfl, count, ite_eq_left rfl]
    exact critical_capacity_exact_of_upper hK hL (hCritical rfl)
  · rw [count, ite_eq_right h.ne']
    rcases le_total L (2*K) with h' | h'
    · rw [edge_middle h.le h']
      exact middle_capacity_exact hP hBall hC hClosed hK hKlo hKhi h h'
    · rw [edge_long h.le h']
      exact final_capacity_exact hBall hK (by linarith only [hKlo]) h' hT

private theorem encode_sq_norm (q : E2) :
    Cyl8Planar.dot (encode q) (encode q) = ‖q‖^2 := by
  rw [Cyl8Planar.dot,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl (fun j _ => by change q j*q j=q j^2; ring)

private theorem encode_disc_sandwich {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) :
    Cyl8Planar.disc 1 ⊆ encode '' P ∧ encode '' P ⊆ Cyl8Planar.disc (109/100) := by
  constructor
  · intro x hx
    refine ⟨P3Cyl8NPlanar15l.encode.symm x,hBall _ ?_,P3Cyl8NPlanar15l.encode.apply_symm_apply x⟩
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    rw [←encode_sq_norm,P3Cyl8NPlanar15l.encode.apply_symm_apply]
    exact hx
  · rintro _ ⟨q,hq,rfl⟩
    change Cyl8Planar.dot (encode q) (encode q) ≤ (109/100:ℝ)^2
    rw [encode_sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hP q hq) 2

private theorem encode_compact {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hClosed : IsClosed P) : IsCompact (encode '' P) := by
  have hp : IsCompact P := (isCompact_closedBall (0:E2) (109/100)).of_isClosed_subset hClosed
    (by intro q hq; simpa only [Metric.mem_closedBall,dist_zero_right] using hP q hq)
  exact hp.image P3Cyl8NPlanar15l.encode.continuous

/-- The disk inclusion already forces the mild scalar lower bounds used by
the spatial certificates. Neither is another assumption in the paper
transfer theorem. -/
theorem planar_minima_lower_from_discs {P : Set E2} {W K : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) : 1≤W ∧ 17/10≤K := by
  have hCompact := encode_compact hP hClosed
  obtain ⟨hin,hout⟩ := encode_disc_sandwich hP hBall
  have hNe : (encode '' P).Nonempty := ⟨0,hin (interior_subset Cyl8Planar.disc_one_interior_zero)⟩
  have hConv : Convex ℝ (encode '' P) := by
    have he : (encode : E2 → Cyl8Planar.Plane)=⇑(WithLp.linearEquiv 2 ℝ Cyl8Planar.Plane) := rfl
    rw [he]
    exact hC.linear_image (WithLp.linearEquiv 2 ℝ Cyl8Planar.Plane).toLinearMap
  constructor
  · obtain ⟨h,hs,f,hf,_,hmin,_⟩ := Cyl8Planar.one_copy_support_formula_proper_and_all hCompact hNe
    have hf' := Cyl8Planar.properFrames_subset_frames hf
    have hm := (Cyl8Planar.oneScore_bounds_of_discs (Cyl8Planar.imageBase_support hs f)
      (Cyl8Planar.imageBase_inner_disc hin hf') (Cyl8Planar.imageBase_outer_disc hout hf')).1
    exact hm.trans (hmin.2 hW.1)
  · obtain ⟨h,hs,f,hf,v,hv,_,hmin⟩ := Cyl8Planar.orthogonal_image_score_attained hCompact hConv hin hout
    have hv' : v≠0 := by
      intro e
      subst v
      have hz : Cyl8Planar.dot (0:Cyl8Planar.Plane) 0 = 1 := hv
      simp [Cyl8Planar.dot] at hz
    have hLow := Cyl8Planar.kappa_le_score (Cyl8Planar.imageBase_support hs f)
      (Cyl8Planar.imageBase_inner_disc hin hf) hv'
    have hS : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hspos : 0<Real.sqrt 2 := by positivity
    have hR : Real.sqrt 2 ≤ (10/7:ℝ) := by
      apply (sq_le_sq₀ hspos.le (by norm_num : (0:ℝ)≤10/7)).1
      nlinarith only [hS]
    have hInv : (7/10:ℝ) ≤ 1/Real.sqrt 2 := (le_div_iff₀ hspos).2 (by linarith)
    have hk : (17/10:ℝ) ≤ Cyl8Planar.kappa := by unfold Cyl8Planar.kappa; linarith
    exact hk.trans (hLow.trans (hmin.2 hK.1))

/-- All four capacity cases at the same canonical edge, with no
conditional upper-bound premises. -/
theorem capacity_profile {P : Set E2} {W K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hL : 0<L) (hWL : W≤L) (hT : L≤cyl8LongThreshold 1) :
    (Fits (UprightPrism L P) cube n (edge L K) ↔ n≤count L K) ∧
      (FitsRefl (UprightPrism L P) cube n (edge L K) ↔ n≤count L K) :=
  capacity_profile_of_short_and_critical hP hBall hC hClosed hW hK hKlo hKhi hL hWL hT
    (P3Cyl8NShortCapacity15x.short_capacity_upper hP hBall hC hClosed hK hKlo hKhi hL)
    (fun _ => P3Cyl8NCritical15w.critical_capacity_upper hP hBall hC hClosed hK hKlo hKhi)

/-- The full normalized geometric transfer, at the paper's hypotheses or
the wider certified ceiling K≤1.763 (inradius 1).  The cube edge is
2L, 2K, or L in the indicated regimes, as encoded by 'edge'.
Rotations attain the capacity; even allowing reflections cannot exceed it. -/
theorem transfer_minimum_and_capacity {P : Set E2} {W K L : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) (hKhi : K≤1763/1000)
    (hWL : W≤L) (hT : L≤cyl8LongThreshold 1) :
    (IsMinEdge (UprightPrism L P) cube 2 (edge L K) ∧
      IsMinEdgeRefl (UprightPrism L P) cube 2 (edge L K)) ∧
    (∀ n : ℕ, (Fits (UprightPrism L P) cube n (edge L K) ↔ n≤count L K) ∧
      (FitsRefl (UprightPrism L P) cube n (edge L K) ↔ n≤count L K)) := by
  obtain ⟨hWlo,hKlo⟩ := planar_minima_lower_from_discs hP hBall hC hClosed hW hK
  have hL : 0<L := by linarith only [hWlo,hWL]
  exact ⟨two_copy_exact_minima hP hBall hC hClosed hW hK hKlo hKhi hL hWL hT,
    fun _ => capacity_profile hP hBall hC hClosed hW hK hKlo hKhi hL hWL hT⟩

#print axioms capacity_profile
#print axioms transfer_minimum_and_capacity
#print axioms planar_minima_lower_from_discs
#print axioms exact_count_of_upper
#print axioms middle_capacity_exact
#print axioms final_capacity_exact
#print axioms short_capacity_exact_of_upper
#print axioms short_capacity_exact
#print axioms critical_capacity_exact_of_upper
#print axioms capacity_profile_of_short_and_critical

end P3Cyl8NProfile15y