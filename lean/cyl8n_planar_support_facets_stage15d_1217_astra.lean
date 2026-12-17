import cyl8n_planar_support_stage15d_1217_astra

/-! Finite nonzero facet normals suffice in the planar score formula. -/
namespace Cyl8Planar
open scoped BigOperators
open Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {J : Type*} [Finite J]

def halfspaceFamily (normal : J→Point ι) (offset : J→ℝ) : Set (Point ι) :=
  {x | ∀ j, dot (normal j) x  ≤  offset j}

omit [DecidableEq ι] in
theorem strict_facets_interior {normal : J→Point ι} {offset : J→ℝ} {x : Point ι}
    (hx : ∀ j, dot (normal j) x < offset j) : x∈interior (halfspaceFamily normal offset) := by
  let U : Set (Point ι) := ⋂ j, {y | dot (normal j) y < offset j}
  have hO : IsOpen U := isOpen_iInter_of_finite
    (fun j => isOpen_lt (continuous_dot (normal j)) continuous_const)
  have hS : U⊆halfspaceFamily normal offset := by
    intro p hp j
    exact (Set.mem_iInter.mp hp j).le
  exact interior_maximal hS hO (Set.mem_iInter.mpr hx)

theorem facet_score_lower_of_origin_excluded {normal : J→Point ι} {offset : J→ℝ}
    {h : Point ι→ℝ} (hs : IsSupport (halfspaceFamily normal offset) h)
    (hn : ∀ j, normal j≠0) {c : Point ι} {k : ℝ}
    (he : (0:Point ι)∉interior (placed c (halfspaceFamily normal offset)))
    (hf : placed c (halfspaceFamily normal offset)⊆box k) :
    ∃ j, score h (normal j)  ≤  k := by
  have he' : -c∉interior (halfspaceFamily normal offset) := by
    intro hc
    apply he
    have H : (0:Point ι)∈(Homeomorph.addLeft c) '' interior (halfspaceFamily normal offset) :=
      ⟨-c,hc,by simp⟩
    rw [(Homeomorph.addLeft c).image_interior] at H
    exact H
  have Hex : ∃ j, offset j ≤ dot (normal j) (-c) := by
    by_contra! Q
    exact he' (strict_facets_interior Q)
  obtain ⟨j,hj⟩ := Hex
  obtain ⟨p,hp,hm⟩ := (hs (normal j)).2
  have hnMax : h (normal j) ≤ offset j := by rw [←hm]; exact hp j
  rw [dot_neg_right] at hj
  exact ⟨j,score_le_of_separating_direction hs (hn j) hf (by linarith only [hj,hnMax])⟩

theorem minimizing_score_found_at_facet {normal : J→Point ι} {offset : J→ℝ}
    {h : Point ι→ℝ} (hs : IsSupport (halfspaceFamily normal offset) h)
    (hn : ∀ j, normal j≠0) {v : Point ι} (hv : v≠0)
    (hw : ∀ i, h (axis i 1)+h (axis i (-1))  ≤  2*score h v)
    (hmin : ∀ w, w≠0 → score h v ≤ score h w) :
    ∃ j, score h (normal j)=score h v := by
  obtain ⟨c,hf,_,hsep,_⟩ := exact_opposite_translation_halfspace hs hv hw
  have he : (0:Point ι)∉interior (placed c (halfspaceFamily normal offset)) := by
    intro H
    have ht := dot_lt_zero_of_interior hv (interior_mono hsep H)
    simp [dot] at ht
  obtain ⟨j,hj⟩ := facet_score_lower_of_origin_excluded hs hn he hf
  exact ⟨j,le_antisymm hj (hmin _ (hn j))⟩

#print axioms facet_score_lower_of_origin_excluded
#print axioms minimizing_score_found_at_facet
end Cyl8Planar
