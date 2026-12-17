import p3_cyl8n_facet_fold_stage15t_1217_astra

/-! CYL8N 15t: every folded angle with the proved width guard has an
actual half-turn witness. A global folded minimum is the actual K. -/
namespace P3Cyl8NFoldedAttainment15t
open Real Set Cyl8Planar P3Cyl8NCap15c P3Cyl8NRegularFacet15t P3Cyl8NRegularLarge15z
open P3Cyl8NNonagonAngles15t

noncomputable def properAngle (t : ℝ) : Frame := (ray (π/4-t),1)

private theorem properAngle_mem (t : ℝ) : properAngle t∈frames :=
  ⟨ray_mem_circle _,by simp [properAngle]⟩

theorem score_at_properAngle {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) {t : ℝ} (ht : t∈Icc 0 (π/4)) :
    score (fun w=>h (pull (properAngle t) w)) (ray (π/4-t))=foldedScore h t := by
  let φ := π/4-t
  let f := properAngle t
  let p := 3*π/4+t
  let q := 5*π/4+t
  have hφ0 : 0≤φ := by dsimp [φ]; linarith [ht.2]
  have hφ1 : φ≤π/4 := by dsimp [φ]; linarith [ht.1]
  have hc : 0 ≤ cos φ := (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).le
  have hsφ : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hP : pull f (axis 0 (-1))=ray p := by
    have hAngle : p=π-φ := by dsimp only [p,φ]; ring
    rw [hAngle]
    ext k; fin_cases k <;> simp [f,φ,properAngle,pull,ray,axis,cos_pi_sub,sin_pi_sub]
  have hQ : pull f (axis 1 (-1))=ray q := by
    have hAngle : q=(π+π/2)-φ := by dsimp only [q,φ]; ring
    rw [hAngle]
    ext k; fin_cases k <;> simp [f,φ,properAngle,pull,ray,axis,sin_sub,cos_sub,sin_add,cos_add]
  have hN : pull f (ray φ)=ray 0 := by
    have hSq := cos_sq_add_sin_sq φ
    ext k
    fin_cases k
    · change cos φ*cos φ+sin φ*sin φ=cos 0
      rw [cos_zero]
      nlinarith only [hSq]
    · simp [f,φ,properAngle,pull,ray]
      ring
  have hH : h (ray 0)=1 := by
    simpa only [normalAngle,Fin.val_zero,Nat.cast_zero,mul_zero,zero_div] using
      support_facet_one hm hs ⟨0,by omega⟩
  change score (fun w=>h (pull f w)) (ray φ)=foldedScore h t
  unfold score weighted mass
  simp only [Fin.sum_univ_two,show ray φ 0=cos φ from rfl,show ray φ 1=sin φ from rfl,
    abs_of_nonneg hc,abs_of_nonneg hsφ,polarity,ite_eq_right (not_lt.mpr hc),ite_eq_right (not_lt.mpr hsφ),
    hN,hH,hP,hQ]
  change (1+(cos φ*h (ray p)+sin φ*h (ray q)))/(cos φ+sin φ)=_
  have hEta : eta=√(2:ℝ)/2 := P3Cyl8NNonagonK15q.eta_eq_sqrt
  have hC : cos φ=eta*(cos t+sin t) := by unfold φ; rw [cos_sub,cos_pi_div_four,sin_pi_div_four,hEta]; ring
  have hS : sin φ=eta*(cos t-sin t) := by unfold φ; rw [sin_sub,cos_pi_div_four,sin_pi_div_four,hEta]; ring
  have htC : 0<cos t := cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩
  have hEta0 : eta≠0 := by linarith [eta_ge]
  change _=eta/cos t+(h (ray p)+h (ray q))/2+tan t*(h (ray p)-h (ray q))/2
  rw [hC,hS,tan_eq_sin_div_cos,
    show eta*(cos t+sin t)+eta*(cos t-sin t)=2*eta*cos t by ring]
  field_simp [htC.ne',hEta0]
  nlinarith only [eta_sq]

theorem folded_angle_fits {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (hR : radius m≤109/100)
    {t : ℝ} (ht : t∈Icc 0 (π/4)) :
    FitsFamily (fun f : frames=>imageBase (regularWallPolygon m) f.val) (foldedScore h t) := by
  let f := properAngle t
  have hf := properAngle_mem t
  let v := ray (π/4-t)
  let P := regularWallPolygon m
  have hs' := imageBase_support hs f
  have hi := imageBase_inner_disc (disc_one_subset_regular_wall m) hf
  have hR' : P⊆disc (109/100) := by
    intro p hp
    have hh : dot p p≤(radius m)^2 := wall_outer_radius hm hp
    exact hh.trans ((sq_le_sq₀ (radius_pos hm).le (by norm_num)).2 hR)
  have ho := imageBase_outer_disc hR' hf
  have hv : v≠0 := circle_nonzero (ray_mem_circle _)
  have hw := narrow_disc_width_condition hs' hi ho hv
  obtain ⟨c,hFit,hOpp,hD⟩ := exact_opposite_translation hs' hv hw
  obtain ⟨g,hg,hEq⟩ := imageBase_halfturn P f hf
  have HE : placed (-c) (imageBase P g) = opposite c (imageBase P f) := by
    rw [hEq,placed_neg_eq_opposite]
  rw [←score_at_properAngle hm hs ht]
  exact ⟨⟨f,hf⟩,⟨g,hg⟩,c,-c,hFit,by rw [HE]; exact hOpp,by rw [HE]; exact hD⟩

theorem least_of_folded_min {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (hR : radius m≤109/100)
    {b : ℝ} (hb : b∈Icc 0 (π/4))
    (hmin : ∀ t∈Icc 0 (π/4), foldedScore h b≤foldedScore h t) :
    P3Cyl8NLower15r.PlanarLeast (base m) (foldedScore h b) := by
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_base]
  refine ⟨folded_angle_fits hm hs hR hb,?_⟩
  intro k hk
  apply any_pack_above_facet_bound hs _ hk
  intro f hf j
  obtain ⟨t,ht,he⟩ := P3Cyl8NFacetFold15t.facet_score_folds hm hs hf j
  rw [he]
  exact hmin t ht

#print axioms score_at_properAngle
#print axioms folded_angle_fits
#print axioms least_of_folded_min
end P3Cyl8NFoldedAttainment15t

