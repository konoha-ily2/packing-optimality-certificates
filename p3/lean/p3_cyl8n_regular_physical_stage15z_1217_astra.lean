import p3_cyl8n_regular_large_stage15z_1217_astra

/-! CYL8N 15z-large physical endpoint: the actual PackLean unit-edge prism
inherits the normalized large-order minimum and complete capacity. -/
namespace P3Cyl8NRegularPhysical15z

open Set PackLean.Formal PackLean.NS5L Cyl8Planar
open P3Cyl8NPlacement15p P3Cyl8NRegularLarge15z P3Cyl8NNonagonPhysical15v
open scoped Pointwise

theorem prism_eq_smul_base {m : ℕ} (hm : 3 ≤ m) (L : ℝ) :
    prism m L = inr m • UprightPrism (L / inr m) (base m) := by
  rw [P3Cyl8NExact15u.upright_eq,encode_base]
  exact P3Cyl8NNonagonSpec15v.prism_eq_smul_regularWall hm L

theorem minEdge_scale_of {a : ℝ} (ha : 0 < a) {F G : ℝ → Prop}
    (hf : ∀ t, G (a*t) ↔ F t) {s : ℝ}
    (hs : IsLeast {t | 0 ≤ t ∧ F t} s) : IsLeast {t | 0 ≤ t ∧ G t} (a*s) := by
  refine ⟨⟨mul_nonneg ha.le hs.1.1,(hf s).2 hs.1.2⟩,?_⟩
  intro t ht
  change 0 ≤ t ∧ G t at ht
  have hEq : a*(t/a)=t := by rw [mul_comm,div_mul_cancel₀ _ ha.ne']
  have hFt : F (t/a) := (hf _).1 (by rw [hEq]; exact ht.2)
  have hle := mul_le_mul_of_nonneg_left (hs.2 ⟨div_nonneg ht.1 ha.le,hFt⟩) ha.le
  rwa [hEq] at hle

theorem physical_regular_large_minimum_and_capacity {m : ℕ} (hm : 17 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ kappa ≤ K ∧
      K ≤ kappa*radius m ∧ K < 174/100 ∧
      ∀ L : ℝ, regularWallW m ≤ L / inr m → L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
      (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
      (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
        (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  obtain ⟨K,hK,hlo,hR,hhi,hprofile⟩ := regular_large_minimum_and_capacity hm
  refine ⟨K,hK,hlo,hR,hhi,?_⟩
  intro L hW hT
  have h3 : 3 ≤ m := by omega
  have hr : 0 < inr m := inr_pos h3
  have hE : (L / inr m = K) ↔ L = inr m*K := by rw [div_eq_iff hr.ne',mul_comm K]
  obtain ⟨⟨hf,hfr⟩,hcap⟩ := hprofile (L / inr m) hW hT
  dsimp only
  rw [prism_eq_smul_base h3]
  refine ⟨⟨minEdge_scale_of hr (fun _ => fits_smul_iff hr.ne') hf,
    minEdge_scale_of hr (fun _ => fitsRefl_smul_iff hr.ne') hfr⟩,?_⟩
  intro n
  rw [fits_smul_iff hr.ne',fitsRefl_smul_iff hr.ne']
  simpa only [P3Cyl8NProfile15y.count,hE] using hcap n

#print axioms prism_eq_smul_base
#print axioms physical_regular_large_minimum_and_capacity

end P3Cyl8NRegularPhysical15z

