import cyl8n_regular_W_all_orders_stage15o_1217_astra
/-! CYL8N stage 15t: exact inradius-one two-copy square half-side for
regular polygon orders m = 4 (mod 8). The endpoint is a global minimum for
both proper poses and all orthogonal poses; no claims about other residues. -/
namespace Cyl8Planar
open Set
open scoped BigOperators

/-- The ray within one half-spacing of a wall reaches that wall, on its
    segment between the two adjacent polygon corners. -/
theorem wall_radial_mem_stage15t {m : ℕ} (hm : 3 ≤ m) (k : ℤ) {d : ℝ}
    (hd0 : -beta m ≤ d) (hd1 : d ≤ beta m) :
    (Real.cos d)⁻¹ • ray (2*beta m*(k:ℝ)+d) ∈ regularWallPolygon m := by
  let a : ℝ := 2*beta m*(k:ℝ)
  let b : ℝ := beta m
  have hb : 0 < b := beta_pos (show 0 < m by omega)
  have h2b : 2*b < Real.pi := twice_beta_lt_pi hm
  have hsin : 0 < Real.sin (2*b) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hb]) h2b
  have hcd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [h2b,hd0],by linarith only [h2b,hd1]⟩
  have hcb : 0 < Real.cos b := cos_beta_pos hm
  have hA : 0 ≤ Real.sin (b-d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hd1]) (by linarith only [h2b,hd0])
  have hB : 0 ≤ Real.sin (b+d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hd0]) (by linarith only [h2b,hd1])
  have hsum : Real.sin (b-d)+Real.sin (b+d)=2*Real.sin b*Real.cos d := by
    rw [Real.sin_sub,Real.sin_add]
    ring
  have hsum' : Real.sin (2*b)*Real.cos d =
      (Real.sin (b-d)+Real.sin (b+d))*Real.cos b := by
    rw [hsum,Real.sin_two_mul]
    ring
  have hleft : ray (a-b)=(Real.cos b) • wallCorner m (k-1) := by
    unfold wallCorner
    rw [smul_smul]
    change ray (a-b)=(Real.cos b*(Real.cos b)⁻¹) • _
    rw [mul_inv_cancel₀ hcb.ne',one_smul]
    congr 1
    dsimp [a,b]
    push_cast
    ring
  have hright : ray (a+b)=(Real.cos b) • wallCorner m k := by
    unfold wallCorner
    rw [smul_smul]
    change ray (a+b)=(Real.cos b*(Real.cos b)⁻¹) • _
    rw [mul_inv_cancel₀ hcb.ne',one_smul]
  have hline : Real.sin (2*b) • ray (a+d) =
      Real.sin (b-d) • ray (a-b)+Real.sin (b+d) • ray (a+b) := by
    have H1 : a-b+(b+d)=a+d := by ring
    have H2 : 2*b-(b+d)=b-d := by ring
    have H3 : a-b+2*b=a+b := by ring
    simpa only [H1,H2,H3] using ray_arc_sine (a-b) (b+d) (2*b)
  intro j
  rw [←dot_ray_entries,dot_smul_right]
  let n := ray (normalAngle m j)
  change (Real.cos d)⁻¹ * dot n (ray (a+d)) ≤ 1
  have hnd : dot n (ray (a+d)) ≤ Real.cos d := by
    apply le_of_mul_le_mul_left _ hsin
    have hh := congrArg (dot n) hline
    simp only [dot_smul_right,dot_add_right,hleft,hright] at hh
    have hkl := wall_corner_mem hm (k-1) j
    have hkr := wall_corner_mem hm k j
    have hl : dot n (wallCorner m (k-1)) ≤ 1 := by simpa only [n,dot_ray_entries] using hkl
    have hr : dot n (wallCorner m k) ≤ 1 := by simpa only [n,dot_ray_entries] using hkr
    have hl' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hcb.le) hA
    have hr' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hcb.le) hB
    rw [hh,hsum']
    linarith only [hl',hr']
  rw [←div_eq_inv_mul]
  exact (div_le_iff₀ hcd).2 (by simpa only [one_mul] using hnd)

/-- Algebraic comparison underlying the sharp K case for m=4 mod 8. -/
theorem quarter_grid_minimax_factor_stage15t {R c e : ℝ}
    (hc : 0<c) (hRc : 1≤R*c) (he : e≤c) :
    1+e*R ≤ R*c+e/c := by
  have hd := mul_nonneg (sub_nonneg.mpr hRc) (sub_nonneg.mpr he)
  apply le_of_mul_le_mul_right _ hc
  calc
    (1+e*R)*c ≤ (1+e*R)*c+(R*c-1)*(c-e) := by linarith only [hd]
    _=(R*c+e/c)*c := by field_simp; ring


theorem angleMod_wallRemainder_stage15t (m : ℕ) (θ : ℝ) :
    wallRemainder m θ=angleMod (2*beta m) θ := rfl

theorem regular_support_period_stage15t {m : ℕ} (hm : 3 ≤ m)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) (k : ℤ) :
    h (ray (θ+(k:ℝ)*(2*beta m)))=h (ray θ) := by
  have hg : 0 < 2*beta m := by
    have hb := beta_pos (show 0 < m by omega)
    linarith only [hb]
  rw [mul_comm (k:ℝ),support_ray_eq hm hs,support_ray_eq hm hs,
    angleMod_wallRemainder_stage15t,angleMod_wallRemainder_stage15t,angleMod_add_intCast hg]

theorem pull_ray_stage15t {f : Frame} (hf : f∈frames) {θ : ℝ}
    (hθ : pull f (axis 0 1)=ray θ) (u : ℝ) :
    pull f (ray u)=ray (θ+f.2*u) := by
  have hθ0 := congrFun hθ 0
  have hθ1 := congrFun hθ 1
  have hf' : f.2=1 ∨ f.2= -1 := by
    have H : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using H
  rcases hf' with hh|hh
  · simp [pull,axis,ray,hh] at hθ0 hθ1
    ext i; fin_cases i <;>
      simp [pull,ray,hh,Real.cos_add,Real.sin_add,←hθ0,←hθ1]
  · simp [pull,axis,ray,hh] at hθ0 hθ1
    ext i; fin_cases i <;>
      simp [pull,ray,hh,sub_eq_add_neg,Real.cos_add,Real.sin_add,
        Real.cos_neg,Real.sin_neg,←hθ0,←hθ1,add_comm]

theorem signed_axis_ray_stage15t {i : Fin 2} {s : ℝ} (hs : s=1 ∨ s= -1) :
    ∃ j : ℤ, axis i s=ray ((j:ℝ)*(Real.pi/2)) := by
  rcases hs with rfl|rfl <;> fin_cases i
  · refine ⟨0,?_⟩
    ext l; fin_cases l <;> simp [axis,ray]
  · refine ⟨1,?_⟩
    ext l; fin_cases l <;> simp [axis,ray]
  · refine ⟨2,?_⟩
    have H : (((2:ℤ):ℝ)*(Real.pi/2))=Real.pi := by norm_num; ring
    rw [H]
    ext l; fin_cases l <;> simp [axis,ray]
  · refine ⟨-1,?_⟩
    ext l; fin_cases l <;> simp [axis,ray,Real.sin_neg,Real.cos_neg]

theorem beta_shift_stage15t {m t : ℕ} (hm : 0<m) (hmr : m=8*t+4) :
    Real.pi/4=(2*(t:ℝ)+1)*beta m := by
  have H := beta_mul_order hm
  have Hn : (m:ℝ)=8*(t:ℝ)+4 := by exact_mod_cast hmr
  rw [Hn] at H
  nlinarith only [H]

theorem signed_wall_common_stage15t {m t : ℕ} (hm : 3 ≤ m) (hmr : m=8*t+4)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h)
    {f : Frame} (hf : f∈frames) {θ : ℝ} (hθ : pull f (axis 0 1)=ray θ)
    (i : Fin 2) {s : ℝ} (hsign : s=1 ∨ s= -1) :
    h (pull f (axis i s))=radius m*Real.cos (wallRemainder m θ-beta m) := by
  obtain ⟨j,hj⟩ := signed_axis_ray_stage15t (i:=i) hsign
  have hquarter := beta_shift_stage15t (show 0 < m by omega) hmr
  have hh : f.2=1 ∨ f.2= -1 := by
    have H : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using H
  obtain ⟨e,he,hE⟩ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (e:ℝ)=f.2 := by
    rcases hh with hh|hh
    · exact ⟨1,Or.inl rfl,by simpa only [Int.cast_one] using hh.symm⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [Int.cast_neg,Int.cast_one] using hh.symm⟩
  have hangle : f.2*((j:ℝ)*(Real.pi/2)) = ((e*j*(2*(t:ℤ)+1):ℤ):ℝ)*(2*beta m) := by
    rw [←hE,show Real.pi/2=2*(Real.pi/4) by ring,hquarter]
    push_cast
    ring
  rw [hj,pull_ray_stage15t hf hθ,hangle,regular_support_period_stage15t hm hs,
    support_ray_eq hm hs]


theorem diagonal_ray_stage15t (v : Plane) :
    ∃ k : ℤ, Odd k ∧ ∀ i, ray ((k:ℝ)*(Real.pi/4)) i=
      Real.cos (Real.pi/4)*polarity (v i) := by
  have hsc : Real.sin (Real.pi/4)=Real.cos (Real.pi/4) := by
    rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
  have hc3 : Real.cos (3*(Real.pi/4))= -Real.cos (Real.pi/4) := by
    rw [show 3*(Real.pi/4)=Real.pi/4+Real.pi/2 by ring,Real.cos_add_pi_div_two,hsc]
  have hs3 : Real.sin (3*(Real.pi/4))=Real.cos (Real.pi/4) := by
    rw [show 3*(Real.pi/4)=Real.pi/4+Real.pi/2 by ring,Real.sin_add_pi_div_two]
  by_cases h0 : v 0<0 <;> by_cases h1 : v 1<0
  · refine ⟨-3,⟨-2,by norm_num⟩,?_⟩
    intro i; fin_cases i <;>
      simp [ray,polarity,h0,h1,neg_mul,Real.cos_neg,Real.sin_neg,hc3,hs3]
  · refine ⟨3,⟨1,by norm_num⟩,?_⟩
    intro i; fin_cases i <;>
      simp [ray,polarity,h0,h1,hc3,hs3]
  · refine ⟨-1,⟨-1,by norm_num⟩,?_⟩
    intro i; fin_cases i <;>
      simp [ray,polarity,h0,h1,neg_mul,Real.cos_neg,Real.sin_neg,hsc]
  · refine ⟨1,⟨0,by norm_num⟩,?_⟩
    intro i; fin_cases i <;>
      simp [ray,polarity,h0,h1,hsc]

theorem diag_grid_point_stage15t {m t : ℕ} (hm : 3 ≤ m) (hmr : m=8*t+4)
    {f : Frame} (hf : f∈frames) {θ : ℝ} (hθ : pull f (axis 0 1)=ray θ)
    {k : ℤ} (hk : Odd k) :
    (Real.cos (wallRemainder m θ-beta m))⁻¹ • pull f (ray ((k:ℝ)*(Real.pi/4)))
      ∈ regularWallPolygon m := by
  have hquarter := beta_shift_stage15t (show 0<m by omega) hmr
  have hh : f.2=1 ∨ f.2= -1 := by
    have H : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using H
  obtain ⟨e,he,hE⟩ : ∃ e : ℤ, Odd e ∧ (e:ℝ)=f.2 := by
    rcases hh with hh|hh
    · exact ⟨1,⟨0,by norm_num⟩,by simpa only [Int.cast_one] using hh.symm⟩
    · exact ⟨-1,⟨-1,by norm_num⟩,by simpa only [Int.cast_neg,Int.cast_one] using hh.symm⟩
  have hg : Odd (e*k*(2*(t:ℤ)+1)) := (he.mul hk).mul ⟨t,rfl⟩
  obtain ⟨n,hn⟩ := hg
  have hangle : f.2*((k:ℝ)*(Real.pi/4)) = ((2*n+1:ℤ):ℝ)*beta m := by
    rw [←hn,←hE,hquarter]
    push_cast
    ring
  let j : ℤ := ⌊θ/(2*beta m)⌋
  let d : ℝ := wallRemainder m θ-beta m
  have harg : θ+((2*n+1:ℤ):ℝ)*beta m=2*beta m*((j+n+1:ℤ):ℝ)+d := by
    dsimp [j,d,wallRemainder]; push_cast; ring
  have hb := wallRemainder_bounds (show 0<m by omega) θ
  rw [pull_ray_stage15t hf hθ,hangle,harg]
  exact wall_radial_mem_stage15t hm (j+n+1) (by linarith only [hb.1])
    (by linarith only [hb.2])

theorem dot_signed_diag_stage15t {v : Plane} {k : ℤ}
    (hk : ∀ i, ray ((k:ℝ)*(Real.pi/4)) i=Real.cos (Real.pi/4)*polarity (v i)) :
    dot v (ray ((k:ℝ)*(Real.pi/4)))=Real.cos (Real.pi/4)*mass v := by
  have H (t : ℝ) : t*polarity t=|t| := by
    by_cases ht : t<0
    · simp [polarity,ht,abs_of_neg ht]
    · simp [polarity,ht,abs_of_nonneg (le_of_not_gt ht)]
  unfold dot mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hk,←H (v i)]
  ring

theorem beta_le_pi_div_four_stage15t {m : ℕ} (hm : 4 ≤ m) : beta m ≤ Real.pi/4 := by
  have hp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have h := mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ m by exact_mod_cast hm) Real.pi_pos.le
  unfold beta
  exact (div_le_iff₀ hp).2 (by linarith only [h])

theorem signed_grid_score_lower_stage15t {m t : ℕ} (hm : 3 ≤ m) (hmr : m=8*t+4)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h)
    {f : Frame} (hf : f∈frames) {v : Plane} (hv : v≠0) :
    1+Real.cos (Real.pi/4)*radius m ≤ score (fun u=>h (pull f u)) v := by
  obtain ⟨θ,hθ⟩ := circle_parameter_exists (pull_first_unit f hf)
  let d := wallRemainder m θ-beta m
  let c := Real.cos d
  let e := Real.cos (Real.pi/4)
  have hb := wallRemainder_bounds (show 0<m by omega) θ
  have hd : |d| ≤ beta m := abs_le.mpr
    ⟨by dsimp [d]; linarith only [hb.1],by dsimp [d]; linarith only [hb.2]⟩
  have hβ := beta_le_pi_div_four_stage15t (show 4≤m by omega)
  have hcos : Real.cos (beta m) ≤ c := by
    dsimp [c]
    rw [←Real.cos_abs d]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hβ,Real.pi_pos]) hd
  have hc := (cos_beta_pos hm).trans_le hcos
  have he : e ≤ c := (Real.cos_le_cos_of_nonneg_of_le_pi (beta_pos (show 0<m by omega)).le
    (by linarith only [Real.pi_pos]) hβ).trans hcos
  have hRc : 1≤radius m*c := by
    rw [←radius_cos hm]
    exact mul_le_mul_of_nonneg_left hcos (radius_pos hm).le
  refine (quarter_grid_minimax_factor_stage15t hc hRc he).trans ?_
  have hwall (i : Fin 2) : h (pull f (axis i (-polarity (v i))))=radius m*c := by
    apply signed_wall_common_stage15t hm hmr hs hf hθ.symm
    by_cases H : v i<0 <;> simp [polarity,H]
  have hw : weighted v (fun u=>h (pull f u))=mass v*(radius m*c) := by
    simp only [weighted,hwall,mass,Finset.sum_mul]
  obtain ⟨k,hk,hdot⟩ := diagonal_ray_stage15t v
  let w := ray ((k:ℝ)*(Real.pi/4))
  have H := diag_grid_point_stage15t hm hmr hf hθ.symm hk
  have hval := (hs (pull f v)).1 _ H
  change dot (pull f v) (c⁻¹ • pull f w) ≤ h (pull f v) at hval
  have Hori : orient f (c⁻¹ • pull f w)=c⁻¹ • w := by
    change orientLinear f (c⁻¹ • pull f w)=_
    rw [map_smul]
    change c⁻¹ • orient f (pull f w)=_
    rw [orient_pull f hf]
  rw [←orient_pull_adjoint f v,Hori,dot_smul_right,dot_signed_diag_stage15t hdot] at hval
  have hvp := mass_pos hv
  unfold score
  rw [hw]
  apply (le_div_iff₀ hvp).2
  calc
    (radius m*c+e/c)*mass v=(c⁻¹*(e*mass v))+mass v*(radius m*c) := by ring
    _ ≤ h (pull f v)+mass v*(radius m*c) := by gcongr


theorem regular_wall_convex_stage15t (m : ℕ) : Convex ℝ (regularWallPolygon m) := by
  intro x hx y hy a b ha hb hab j
  have hx' := mul_le_mul_of_nonneg_left (hx j) ha
  have hy' := mul_le_mul_of_nonneg_left (hy j) hb
  change Real.cos (normalAngle m j) * (a*x 0+b*y 0) +
    Real.sin (normalAngle m j) * (a*x 1+b*y 1) ≤ 1
  nlinarith only [hx',hy',hab]

theorem canonical_score_four_stage15t {m t : ℕ} (hm : 3 ≤ m) (hmr : m=8*t+4)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) :
    let f := frameForAngle 0
    let v := ray (Real.pi/4-beta m)
    score (fun u=>h (pull f u)) v=1+Real.cos (Real.pi/4)*radius m := by
  let f := frameForAngle 0
  let α := Real.pi/4-beta m
  let v := ray α
  change score (fun u=>h (pull f u)) v=_
  have hf : f∈frames := properFrames_subset_frames (frameForAngle_proper 0)
  have hf1 : pull f (axis 0 1)=ray 0 := frameForAngle_first 0
  have hb := beta_pos (show 0<m by omega)
  have hβ := beta_le_pi_div_four_stage15t (show 4≤m by omega)
  have hα0 : 0 ≤ α := by dsimp [α]; linarith only [hβ]
  have hα1 : α ≤ Real.pi/4 := by dsimp [α]; linarith only [hb]
  have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hα0,Real.pi_pos],by linarith only [hα1,Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0
    (by linarith only [hα1,Real.pi_pos])
  have hsc : Real.sin (Real.pi/4)=Real.cos (Real.pi/4) := by
    rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
  have hM : mass v=Real.cos α+Real.sin α := by
    simp [mass,v,ray,Fin.sum_univ_two,abs_of_nonneg hcos,abs_of_nonneg hsin]
  have hM' : Real.cos (Real.pi/4)*mass v=Real.cos (beta m) := by
    have HC := Real.cos_sub (Real.pi/4) α
    rw [hsc] at HC
    calc
      _=Real.cos (Real.pi/4)*Real.cos α+Real.sin α*Real.cos (Real.pi/4) := by
        rw [hM]
        ring
      _=Real.cos (Real.pi/4-α) := by linarith only [HC]
      _=Real.cos (beta m) := by
        congr 1
        dsimp [α]; ring
  have hquarter := beta_shift_stage15t (show 0<m by omega) hmr
  have hangle : α=2*beta m*((t:ℤ):ℝ) := by
    dsimp [α]; rw [hquarter]; push_cast; ring
  have hrem : wallRemainder m α=0 := by
    rw [angleMod_wallRemainder_stage15t,hangle]
    simpa only [add_zero] using (angleMod_of_parts (g:=2*beta m)
      (by linarith only [hb]) (t:ℤ) (s:=0) le_rfl (by linarith only [hb]))
  have hz : wallRemainder m 0=0 := by simp [wallRemainder]
  have hwall (i : Fin 2) (s : ℝ) (hsgn : s=1 ∨ s= -1) : h (pull f (axis i s))=1 := by
    rw [signed_wall_common_stage15t hm hmr hs hf hf1 _ hsgn,hz,zero_sub,Real.cos_neg,radius_cos hm]
  have hw : weighted v (fun u=>h (pull f u))=mass v := by
    have H (j : Fin 2) : h (pull f (axis j (-polarity (v j))))=1 :=
      hwall j _ (by by_cases H : v j<0 <;> simp [polarity,H])
    simp only [weighted,H,mul_one,mass]
  have hfv : h (pull f v)=1 := by
    change h (pull f (ray α))=1
    rw [pull_ray_stage15t hf hf1]
    have hfd : f.2=1 := rfl
    rw [hfd,one_mul,zero_add,support_ray_eq hm hs,hrem,zero_sub,Real.cos_neg,radius_cos hm]
  have hvn : v≠0 := circle_nonzero (ray_mem_circle α)
  change (h (pull f v)+weighted v (fun u=>h (pull f u)))/mass v=_
  rw [hfv,hw,div_eq_iff (mass_pos hvn).ne']
  have H : Real.cos (Real.pi/4)*radius m*mass v=1 := by
    rw [mul_comm (Real.cos (Real.pi/4)),mul_assoc,hM',radius_cos hm]
  linarith only [H,show (1+Real.cos (Real.pi/4)*radius m)*mass v=
    mass v+Real.cos (Real.pi/4)*radius m*mass v by ring]

/-- The exact normalized K in the class m=4 (mod 8), both for proper
    rotations alone and when arbitrary orthogonal poses are allowed. -/
theorem regular_wall_K_four_mod_eight_stage15t {m t : ℕ}
    (hm : 3 ≤ m) (hmr : m=8*t+4) :
    IsLeast {k | FitsFamily (fun a : frames=>imageBase (regularWallPolygon m) a.val) k}
      (1+Real.cos (Real.pi/4)*radius m) ∧
    IsLeast {k | FitsFamily (fun a : properFrames=>imageBase (regularWallPolygon m) a.val) k}
      (1+Real.cos (Real.pi/4)*radius m) := by
  let P := regularWallPolygon m
  let K := 1+Real.cos (Real.pi/4)*radius m
  let f := frameForAngle 0
  let v := ray (Real.pi/4-beta m)
  have hin : disc 1⊆P := disc_one_subset_regular_wall m
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact hm)
    ⟨0,hin (interior_subset disc_one_interior_zero)⟩
  have hfp : f∈properFrames := frameForAngle_proper 0
  have hf := properFrames_subset_frames hfp
  have hfs : pull f (axis 0 1)=ray 0 := frameForAngle_first 0
  have hK : score (fun u=>h (pull f u)) v=K := canonical_score_four_stage15t hm hmr hs
  have hpos : 0 ≤ Real.cos (Real.pi/4)*radius m := by
    have hev : 0 ≤ Real.cos (Real.pi/4) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
    exact mul_nonneg hev (radius_pos hm).le
  have hwall (i : Fin 2) (s : ℝ) (hsn : s=1 ∨ s= -1) :
      h (pull f (axis i s))=1 := by
    have H := signed_wall_common_stage15t hm hmr hs hf hfs i hsn
    simpa only [show wallRemainder m 0=0 by simp [wallRemainder],zero_sub,Real.cos_neg,
      radius_cos hm] using H
  have hwidth : ∀ i, h (pull f (axis i 1))+h (pull f (axis i (-1))) ≤
      2*score (fun u=>h (pull f u)) v := by
    intro i
    rw [hwall i 1 (Or.inl rfl),hwall i (-1) (Or.inr rfl),hK]
    dsimp [K]
    linarith only [hpos]
  obtain ⟨c,hc,hd,hdis⟩ := exact_opposite_translation (imageBase_support hs f)
    (circle_nonzero (ray_mem_circle (Real.pi/4-beta m))) hwidth
  have hfit := proper_pair_of_opposites hfp hc hd hdis
  rw [hK] at hfit
  have hl (k : ℝ) (hk : FitsFamily (fun a : frames=>imageBase P a.val) k) : K≤k := by
    obtain ⟨a,w,hw,hk'⟩ := pair_score_lower
      (fun a : frames=>imageBase_convex (regular_wall_convex_stage15t m) a.val)
      (fun a : frames=>⟨0,interior_mono (imageBase_inner_disc hin a.property) disc_one_interior_zero⟩)
      (fun a : frames=>imageBase_support hs a.val) hk
    exact (signed_grid_score_lower_stage15t hm hmr hs a.property hw).trans hk'
  exact ⟨⟨fit_proper_to_all hfit,hl⟩,⟨hfit,fun _ hk=>hl _ (fit_proper_to_all hk)⟩⟩


theorem regular_wall_K_twelve_stage15t :
    IsLeast {k | FitsFamily (fun a : frames=>imageBase (regularWallPolygon 12) a.val) k}
      (Real.sqrt 3) ∧
    IsLeast {k | FitsFamily (fun a : properFrames=>imageBase (regularWallPolygon 12) a.val) k}
      (Real.sqrt 3) := by
  have hrad : 1+Real.cos (Real.pi/4)*radius 12=Real.sqrt 3 := by
    have hb : beta 12=Real.pi/4-Real.pi/6 := by unfold beta; norm_num; ring
    have hs3 := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
    have hp2 := Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)
    have hp3 := Real.sqrt_pos.mpr (show (0:ℝ)<3 by norm_num)
    unfold radius
    rw [hb,Real.cos_sub,Real.cos_pi_div_four,Real.sin_pi_div_four,
      Real.cos_pi_div_six,Real.sin_pi_div_six]
    have h0 : Real.sqrt 2/2*(Real.sqrt 3/2)+Real.sqrt 2/2*(1/2)≠0 := by positivity
    field_simp
    nlinarith only [hs3]
  simpa only [hrad] using regular_wall_K_four_mod_eight_stage15t (m:=12) (t:=1) (by omega) (by omega)

#print axioms regular_wall_K_twelve_stage15t
#print axioms regular_wall_K_four_mod_eight_stage15t
#print axioms signed_grid_score_lower_stage15t
#print axioms signed_wall_common_stage15t
#print axioms wall_radial_mem_stage15t
#print axioms quarter_grid_minimax_factor_stage15t
end Cyl8Planar
