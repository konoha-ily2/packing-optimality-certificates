import cyl8n_regular_directional_support_stage15o_1217_astra

/-! Actual folded wall supports for the regular orders `m ≡ 2,6 (mod 8)`.
    The angle is measured after the chosen facet normal is put at zero.
    This file does not reduce arbitrary configurations to this frame. -/
namespace P3Cyl8NEvenArcs15t

open Real Set Cyl8Planar

noncomputable def halfStep (m : ℕ) : ℝ := beta m/2
noncomputable def evenSign (m : ℕ) : ℝ := if m%8=2 then -1 else 1
noncomputable def raySupport (m : ℕ) (t : ℝ) : ℝ :=
  radius m*cos (wallRemainder m t-beta m)

private theorem support_arc_value {m : ℕ} (hm : 3≤m) (j : ℤ) {s : ℝ}
    (hs₀ : 0≤s) (hs₁ : s≤2*beta m) :
    raySupport m (2*beta m*(j:ℝ)+s)=radius m*cos (s-beta m) := by
  obtain ⟨hA,x,hx,hxE⟩ := support_in_wall_arc hm j hs₀ hs₁
  obtain ⟨hB,y,hy,hyE⟩ := regular_wall_directional_support hm (2*beta m*(j:ℝ)+s)
  unfold raySupport
  exact le_antisymm (hyE ▸ hA y hy) (hxE ▸ hB x hx)

private theorem offsets_two {m : ℕ} (hm : 0<m) (hmod : m%8=2) :
    ∃ j k : ℤ, 3*π/4=2*beta m*(j:ℝ)+3*halfStep m ∧
      5*π/4=2*beta m*(k:ℝ)+halfStep m := by
  let p := m/8
  have hma : (m:ℝ)=8*(p:ℝ)+2 := by exact_mod_cast (show m=8*p+2 by dsimp only [p]; omega)
  have hb := beta_mul_order hm
  have hh := congrArg (fun t : ℝ => beta m*t) hma
  refine ⟨3*(p:ℤ),5*(p:ℤ)+1,?_,?_⟩ <;> unfold halfStep <;> push_cast <;>
    nlinarith only [hh,hb]

private theorem offsets_six {m : ℕ} (hm : 0<m) (hmod : m%8=6) :
    ∃ j k : ℤ, 3*π/4=2*beta m*(j:ℝ)+halfStep m ∧
      5*π/4=2*beta m*(k:ℝ)+3*halfStep m := by
  let p := m/8
  have hma : (m:ℝ)=8*(p:ℝ)+6 := by exact_mod_cast (show m=8*p+6 by dsimp only [p]; omega)
  have hb := beta_mul_order hm
  have hh := congrArg (fun t : ℝ => beta m*t) hma
  refine ⟨3*(p:ℤ)+2,5*(p:ℤ)+3,?_,?_⟩ <;> unfold halfStep <;> push_cast <;>
    nlinarith only [hh,hb]

private theorem support_low_offset {m : ℕ} (hm : 3≤m) (j : ℤ) {t : ℝ}
    (ht₀ : 0≤t) (ht₁ : t≤3*halfStep m) :
    raySupport m (2*beta m*(j:ℝ)+halfStep m+t)=radius m*cos (t-halfStep m) := by
  have hh : 0≤halfStep m := by unfold halfStep; exact div_nonneg (beta_pos (show 0<m by omega)).le (by norm_num)
  have he : halfStep m+t≤2*beta m := by unfold halfStep at *; linarith
  rw [add_assoc,support_arc_value hm j (add_nonneg hh ht₀) he]
  congr 2; unfold halfStep; ring

private theorem support_high_early {m : ℕ} (hm : 3≤m) (j : ℤ) {t : ℝ}
    (ht₀ : 0≤t) (ht₁ : t≤halfStep m) :
    raySupport m (2*beta m*(j:ℝ)+3*halfStep m+t)=radius m*cos (t+halfStep m) := by
  have hh : 0≤halfStep m := by unfold halfStep; exact div_nonneg (beta_pos (show 0<m by omega)).le (by norm_num)
  have he : 3*halfStep m+t≤2*beta m := by unfold halfStep at *; linarith
  rw [add_assoc,support_arc_value hm j (by positivity) he]
  congr 2; unfold halfStep; ring

private theorem support_high_middle {m : ℕ} (hm : 3≤m) (j : ℤ) {t : ℝ}
    (ht₀ : halfStep m≤t) (ht₁ : t≤3*halfStep m) :
    raySupport m (2*beta m*(j:ℝ)+3*halfStep m+t)=radius m*cos (t-3*halfStep m) := by
  have hh : 0≤halfStep m := by unfold halfStep; exact div_nonneg (beta_pos (show 0<m by omega)).le (by norm_num)
  have he : t-halfStep m≤2*beta m := by unfold halfStep at *; linarith
  have hshift : 2*beta m*(j:ℝ)+3*halfStep m+t =
      2*beta m*((j+1:ℤ):ℝ)+(t-halfStep m) := by unfold halfStep; push_cast; ring
  rw [hshift,support_arc_value hm (j+1) (sub_nonneg.mpr ht₀) he]
  congr 2; unfold halfStep; ring

/-- First folded interval, with explicit opposite-wall supports for both
    residue classes. -/
theorem even_first_wall_supports {m : ℕ} (hm : 3≤m) (hmod : m%8=2 ∨ m%8=6) {t : ℝ}
    (ht₀ : 0≤t) (ht₁ : t≤halfStep m) :
    raySupport m (3*π/4+t)=radius m*cos (t-evenSign m*halfStep m) ∧
    raySupport m (5*π/4+t)=radius m*cos (t+evenSign m*halfStep m) := by
  have hpos : 0<m := by omega
  have hh : 0≤halfStep m := by unfold halfStep; exact div_nonneg (beta_pos hpos).le (by norm_num)
  have ht' : t≤3*halfStep m := by linarith
  rcases hmod with hmod | hmod
  · obtain ⟨j,k,hx,hy⟩ := offsets_two hpos hmod
    simp only [evenSign,hmod,ite_true,hx,hy,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg]
    exact ⟨support_high_early hm j ht₀ ht₁,support_low_offset hm k ht₀ ht'⟩
  · obtain ⟨j,k,hx,hy⟩ := offsets_six hpos hmod
    simp only [evenSign,hmod,show ¬(6:ℕ)=2 by decide,ite_false,one_mul,hx,hy]
    exact ⟨support_low_offset hm j ht₀ ht',support_high_early hm k ht₀ ht₁⟩

/-- Middle folded interval: exactly the appropriate one of the two
    support rays has crossed its first facet. -/
theorem even_middle_wall_supports {m : ℕ} (hm : 3≤m) (hmod : m%8=2 ∨ m%8=6) {t : ℝ}
    (ht₀ : halfStep m≤t) (ht₁ : t≤3*halfStep m) :
    raySupport m (3*π/4+t)=radius m*cos (t-2*halfStep m+evenSign m*halfStep m) ∧
    raySupport m (5*π/4+t)=radius m*cos (t-2*halfStep m-evenSign m*halfStep m) := by
  have hpos : 0<m := by omega
  have hh : 0≤halfStep m := by unfold halfStep; exact div_nonneg (beta_pos hpos).le (by norm_num)
  have htn := hh.trans ht₀
  rcases hmod with hmod | hmod
  · obtain ⟨j,k,hx,hy⟩ := offsets_two hpos hmod
    simp only [evenSign,hmod,ite_true,hx,hy]
    rw [show t-2*halfStep m+(-1:ℝ)*halfStep m=t-3*halfStep m by ring,
      show t-2*halfStep m-(-1:ℝ)*halfStep m=t-halfStep m by ring]
    exact ⟨support_high_middle hm j ht₀ ht₁,support_low_offset hm k htn ht₁⟩
  · obtain ⟨j,k,hx,hy⟩ := offsets_six hpos hmod
    simp only [evenSign,hmod,show ¬(6:ℕ)=2 by decide,ite_false,hx,hy,one_mul]
    rw [show t-2*halfStep m+halfStep m=t-halfStep m by ring,
      show t-2*halfStep m-halfStep m=t-3*halfStep m by ring]
    exact ⟨support_low_offset hm j htn ht₁,support_high_middle hm k ht₀ ht₁⟩

theorem ray_support_ge_one {m : ℕ} (hm : 3≤m) (t : ℝ) : 1≤raySupport m t := by
  have hDisk : ray t∈disc 1 := by
    change dot (ray t) (ray t)≤(1:ℝ)^2
    rw [dot_ray,sub_self,cos_zero]
    norm_num
  have h := (regular_wall_directional_support hm t).1 _ (disc_one_subset_regular_wall m hDisk)
  rw [dot_ray,sub_self,cos_zero] at h
  exact h

#print axioms ray_support_ge_one
#print axioms even_first_wall_supports
#print axioms even_middle_wall_supports

end P3Cyl8NEvenArcs15t
