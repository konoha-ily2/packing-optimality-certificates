import cyl8n_planar_support_frames_stage15d_1217_astra

/-! CYL8N 15j: the one-copy square parameter W. The support formula,
attainment, and proper-vs-all orientation assertion apply even to a
nonempty compact base that is not convex. -/
namespace Cyl8Planar
open scoped Topology BigOperators
open Set

noncomputable def halfWidth (h : Plane → ℝ) (i : Fin 2) : ℝ :=
  (h (axis i 1) + h (axis i (-1))) / 2

noncomputable def oneScore (h : Plane → ℝ) : ℝ :=
  max (halfWidth h 0) (halfWidth h 1)

noncomputable def midrangeTranslation (h : Plane → ℝ) : Plane :=
  fun i => (h (axis i (-1)) - h (axis i 1)) / 2

theorem halfWidth_le_oneScore (h : Plane → ℝ) (i : Fin 2) : halfWidth h i ≤ oneScore h := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem oneScore_le_of_fit {P : Set Plane} {h : Plane → ℝ} (hs : IsSupport P h)
    {c : Plane} {k : ℝ} (hf : placed c P ⊆ box k) :
    oneScore h ≤ k := by
  apply max_le
  · have H := (walls_iff hs c k).1 hf 0
    unfold halfWidth
    linarith only [H.1,H.2]
  · have H := (walls_iff hs c k).1 hf 1
    unfold halfWidth
    linarith only [H.1,H.2]

theorem oneScore_midrange_fits {P : Set Plane} {h : Plane → ℝ} (hs : IsSupport P h) :
    placed (midrangeTranslation h) P ⊆ box (oneScore h) := by
  apply (walls_iff hs _ _).2
  intro j
  have H := halfWidth_le_oneScore h j
  unfold halfWidth at H
  simp only [midrangeTranslation]
  exact ⟨by linarith only [H],by linarith only [H]⟩

/-- Translation can choose the two midranges independently. -/
theorem one_copy_translates_iff {P : Set Plane} {h : Plane → ℝ}
    (hs : IsSupport P h) {k : ℝ} :
    (∃ c : Plane, placed c P ⊆ box k) ↔ oneScore h ≤ k := by
  constructor
  · rintro ⟨c,hc⟩
    exact oneScore_le_of_fit hs hc
  · intro hl
    refine ⟨midrangeTranslation h,(oneScore_midrange_fits hs).trans ?_⟩
    intro x hx j
    exact ⟨(neg_le_neg hl).trans (hx j).1,(hx j).2.trans hl⟩

def SingleFits (T : Set Frame) (P : Set Plane) (k : ℝ) : Prop :=
  ∃ f ∈ T, ∃ c, placed c (imageBase P f) ⊆ box k

theorem single_fit_proper_of_all {P : Set Plane} {k : ℝ} (hp : SingleFits frames P k) :
    SingleFits properFrames P k := by
  obtain ⟨f,hf,c,hc⟩ := hp
  have ht : f.2=1 ∨ f.2= -1 := by
    have hh : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  rcases ht with ht | ht
  · exact ⟨f,⟨hf.1,Set.mem_singleton_iff.mpr ht⟩,c,hc⟩
  · refine ⟨mirrorFrame f,mirrorFrame_proper f hf ht,mirror c,?_⟩
    rw [←mirror_image_placed]
    rintro _ ⟨x,hx,rfl⟩
    exact mirror_box (hc hx)

theorem single_fit_all_iff_proper {P : Set Plane} {k : ℝ} :
    SingleFits frames P k ↔ SingleFits properFrames P k :=
  ⟨single_fit_proper_of_all,fun ⟨f,hf,c,hc⟩=>⟨f,properFrames_subset_frames hf,c,hc⟩⟩

theorem continuous_frame_oneScore {h : Plane → ℝ} (hh : Continuous h) :
    Continuous (fun f : Frame => oneScore (fun u => h (pull f u))) := by
  have H (i : Fin 2) (r : ℝ) : Continuous (fun f : Frame => h (pull f (axis i r))) :=
    hh.comp (continuous_pull.comp
      (show Continuous (fun f : Frame => (f,axis i r)) from
        continuous_id.prodMk (show Continuous (fun _ : Frame => axis i r) from continuous_const)))
  have HW (i : Fin 2) : Continuous (fun f : Frame => halfWidth (fun u => h (pull f u)) i) :=
    ((H i 1).add (H i (-1))).div_const 2
  exact (HW 0).max (HW 1)

/-- A minimum over all support frames is attained by a proper frame,
and both are the least half-side for an actual translated copy. -/
theorem one_copy_support_formula_proper_and_all {P : Set Plane} (hP : IsCompact P)
    (hn : P.Nonempty) :
    ∃ h : Plane → ℝ, IsSupport P h ∧ ∃ f∈properFrames,
      (∀ g∈frames, oneScore (fun u=>h (pull f u)) ≤ oneScore (fun u=>h (pull g u))) ∧
      IsLeast {k | SingleFits frames P k} (oneScore (fun u=>h (pull f u))) ∧
      IsLeast {k | SingleFits properFrames P k} (oneScore (fun u=>h (pull f u))) := by
  obtain ⟨h,hs⟩ := compact_support_exists hP hn
  obtain ⟨b,hb,hbMax⟩ := hP.exists_isMaxOn hn (continuous_norm.continuousOn)
  have hh : Continuous h := continuous_support_of_coordinate_bound hs (norm_nonneg b)
    (fun q hq i=>by
      rw [←Real.norm_eq_abs]
      exact (norm_le_pi_norm q i).trans (hbMax hq))
  let fval : Frame → ℝ := fun f=>oneScore (fun u=>h (pull f u))
  have hv : Continuous fval := continuous_frame_oneScore hh
  obtain ⟨f,hf,hm⟩ := frames_compact.exists_isMinOn frames_nonempty hv.continuousOn
  have hAt : SingleFits frames P (fval f) :=
    ⟨f,hf,midrangeTranslation (fun u=>h (pull f u)),oneScore_midrange_fits (imageBase_support hs f)⟩
  obtain ⟨g,hg,c,hc⟩ := single_fit_proper_of_all hAt
  have hfg : fval f ≤ fval g := hm (properFrames_subset_frames hg)
  have hgf : fval g ≤ fval f := oneScore_le_of_fit (imageBase_support hs g) hc
  have Heq : fval g=fval f := le_antisymm hgf hfg
  refine ⟨h,hs,g,hg,?_,?_,?_⟩
  · intro a ha
    change fval g ≤ fval a
    rw [Heq]
    exact hm ha
  · constructor
    · exact ⟨g,properFrames_subset_frames hg,_,oneScore_midrange_fits (imageBase_support hs g)⟩
    · rintro k ⟨a,ha,ca,hca⟩
      have hfa : fval f≤fval a := hm ha
      change fval g ≤ k
      rw [Heq]
      exact hfa.trans (oneScore_le_of_fit (imageBase_support hs a) hca)
  · constructor
    · exact ⟨g,hg,_,oneScore_midrange_fits (imageBase_support hs g)⟩
    · rintro k ⟨a,ha,ca,hca⟩
      have hfa : fval f≤fval a := hm (properFrames_subset_frames ha)
      change fval g ≤ k
      rw [Heq]
      exact hfa.trans (oneScore_le_of_fit (imageBase_support hs a) hca)

/-- Local disk comparison gives the W bounds used in the manuscript. -/
theorem oneScore_bounds_of_discs {P : Set Plane} {h : Plane → ℝ}
    (hs : IsSupport P h) (hin : disc 1 ⊆ P) (hout : P ⊆ disc (109/100)) :
    1 ≤ oneScore h ∧ oneScore h ≤ 109/100 ∧ oneScore h < kappa := by
  have H1 (j : Fin 2) : 1 ≤ halfWidth h j := by
    obtain ⟨ha,hb⟩ := support_ge_one_on_signed_axis hs hin j
    unfold halfWidth
    linarith only [ha,hb]
  have H2 (j : Fin 2) : halfWidth h j ≤ 109/100 := by
    have H := width_le_of_disc (by norm_num) hs hout j
    unfold halfWidth
    linarith only [H]
  have hm : oneScore h ≤ 109/100 := max_le (H2 0) (H2 1)
  exact ⟨(H1 0).trans (le_max_left _ _),hm,by linarith only [hm,kappa_ge_three_halves]⟩

#print axioms one_copy_translates_iff
#print axioms single_fit_all_iff_proper
#print axioms one_copy_support_formula_proper_and_all
#print axioms oneScore_bounds_of_discs
end Cyl8Planar
