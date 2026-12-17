import p3_cyl8n_regular_transfer_stage15z_1217_astra

/-! Exact planar K for normalized regular polygons with 8 | m.
All oriented negative walls and the separator used here are side normals. -/
namespace P3Cyl8NRegularOctuple15z

open Set Real PackLean.Formal Cyl8Planar
open P3Cyl8NRegularLarge15z
open P3Cyl8NSupport15c P3Cyl8NPlanar15l

theorem radius_le_109_of_ge_eight {m : ℕ} (hm : 8 ≤ m) : radius m ≤ (109/100:ℝ) := by
  have h3 : 3≤ m := by omega
  have b0 : 0<beta m := beta_pos (by omega)
  have hc : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ)< m := by linarith only [hc]
  have B : beta m≤(315/100:ℝ)/8 := by
    unfold beta
    exact (div_le_iff₀ hp).2 (by nlinarith only [Real.pi_lt_d2.le,hc])
  have U := pow_le_pow_left₀ b0.le B 2
  have L : (100/109:ℝ)≤cos (beta m) := by
    have H := Real.one_sub_sq_div_two_le_cos (x:=beta m)
    linarith only [U,H]
  unfold radius
  rw [←one_div]
  exact (div_le_iff₀ (cos_beta_pos h3)).2 (by linarith only [L])

theorem kappa_lt_174 : kappa < (174/100:ℝ) := by
  have h2 : 0 < √(2:ℝ) := by positivity
  have hs : (7/5:ℝ) ≤ √(2:ℝ) := by
    apply (sq_le_sq₀ (by norm_num) h2.le).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have H : 1/√(2:ℝ) ≤ 5/7 := (div_le_iff₀ h2).2 (by linarith only [hs])
  unfold kappa
  linarith only [H]

private theorem side_support {m : ℕ} (hm : 3≤ m)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h)
    (k : ℤ) : h (ray (2*beta m*(k:ℝ)))=1 := by
  have hb := beta_pos (m:=m) (by omega)
  have H := support_in_wall_arc hm k (s:=0) (by norm_num) (by linarith only [hb])
  simp only [add_zero,zero_sub,Real.cos_neg,radius_cos hm] at H
  obtain ⟨x,hx,e⟩ := (hs (ray (2*beta m*(k:ℝ)))).2
  obtain ⟨y,hy,f⟩ := H.2
  exact le_antisymm (e ▸ H.1 x hx) (f ▸ (hs (ray (2*beta m*(k:ℝ)))).1 y hy)

private theorem octuple_score {m : ℕ} (hm : 8 ≤ m) (hd : 8 ∣ m)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) :
    score h (ray (π/4))=kappa := by
  have h3 : 3≤ m := by omega
  obtain ⟨n,hn⟩ := hd
  have a := beta_mul_order (m:=m) (by omega)
  have hβ : beta m*(8*(n:ℝ))=π := by
    rw [←show (m:ℝ)=8*(n:ℝ) by exact_mod_cast hn]
    exact a
  have d0 : 2*beta m*((n:ℤ):ℝ)=π/4 := by
    push_cast
    linarith only [hβ]
  have dX : 2*beta m*((4*(n:ℤ):ℤ):ℝ)=π := by
    push_cast
    linarith only [hβ]
  have dY : 2*beta m*(((-2)*(n:ℤ):ℤ):ℝ)= -(π/2) := by
    push_cast
    linarith only [hβ]
  have h0 := side_support h3 hs (n:ℤ)
  have hx := side_support h3 hs (4*(n:ℤ))
  have hy := side_support h3 hs ((-2)*(n:ℤ))
  rw [d0] at h0
  rw [dX] at hx
  rw [dY] at hy
  have ex : ray π=axis 0 (-1) := by
    ext j
    fin_cases j <;> simp [ray,axis]
  have ey : ray (-(π/2))=axis 1 (-1) := by
    ext j
    fin_cases j <;> simp [ray,axis,Real.sin_neg,Real.cos_neg]
  rw [ex] at hx
  rw [ey] at hy
  let z : ℝ := √2/2
  have hz : 0<z := by dsimp [z]; positivity
  have hz0 : cos (π/4)=z := Real.cos_pi_div_four
  have hz1 : sin (π/4)=z := Real.sin_pi_div_four
  have F : score h (ray (π/4)) = (1+(z+z))/(z+z) := by
    rw [score,h0]
    simp [weighted,mass,Fin.sum_univ_two,ray,hz0,hz1,abs_of_pos hz,polarity,
      not_lt.mpr hz.le,hx,hy] <;> ring
  rw [F]
  unfold kappa z
  have hu : 0 < √(2:ℝ) := by positivity
  field_simp [hu.ne']
  ring

/-- The real planar two-copy optimum, not merely a witness, for all positive
multiples of eight. -/
theorem octuple_planarLeast {m : ℕ} (hm : 8 ≤ m) (hd : 8 ∣ m) :
    P3Cyl8NLower15r.PlanarLeast (base m) kappa := by
  have h3 : 3≤ m := by omega
  let P := regularWallPolygon m
  have hp : Convex ℝ P := by
    rw [show P=regularWallPolygon m from rfl,←cornerHull_eq_regularWallPolygon h3]
    exact convex_convexHull ℝ _
  have hin : disc 1⊆P := disc_one_subset_regular_wall m
  have hout : P⊆disc (109/100) := by
    intro q hq
    have H : dot q q≤(radius m)^2 := wall_outer_radius h3 hq
    change dot q q≤(109/100:ℝ)^2
    exact H.trans ((sq_le_sq₀ (radius_pos h3).le (by norm_num)).2 (radius_le_109_of_ge_eight hm))
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact h3)
    ⟨0,hin (interior_subset disc_one_interior_zero)⟩
  let f : Frame := (ray 0,1)
  have hf : f∈frames := ⟨ray_mem_circle 0,by simp [f]⟩
  have hId (u : Plane) : pull f u=u := by
    ext i
    fin_cases i <;> simp [f,ray,pull]
  let v := ray (π/4)
  have hn : v≠0 := circle_nonzero (ray_mem_circle _)
  have E : score (fun z => h (pull f z)) v = kappa := by
    simp only [hId]
    exact octuple_score hm hd hs
  have A := least_narrow_disc_family_halfside
    (fun f : frames => imageBase_convex hp f.val)
    (fun f : frames => imageBase_support hs f.val)
    (fun f : frames => imageBase_inner_disc hin f.property)
    (fun f : frames => imageBase_outer_disc hout f.property)
    (fun f : frames => by
      obtain ⟨b,hb,B⟩ := imageBase_halfturn P f.val f.property
      exact ⟨⟨b,hb⟩,B⟩)
    (⟨f,hf⟩ : frames) hn
    (fun b w hw => by
      change score (fun z => h (pull f z)) v ≤ score (fun z => h (pull b.val z)) w
      rw [E]
      exact kappa_le_score (imageBase_support hs b.val) (imageBase_inner_disc hin b.property) hw)
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_base]
  rw [show score (fun z => h (pull (⟨f,hf⟩ : frames).val z)) v = kappa from E] at A
  exact A

#print axioms radius_le_109_of_ge_eight
#print axioms kappa_lt_174
#print axioms octuple_planarLeast
end P3Cyl8NRegularOctuple15z
