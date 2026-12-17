import p3_cyl8n_stage15r_lower_transfer_1217_astra
import p3_cyl8n_stage15m_upper_transfer_1217_astra

/-! CYL8N §8.4: integrate the genuine planar attainment constructions
with the centre/length lower bounds. Both packing specifications are
proved at the same explicit edge. No capacity claim beyond n=2. -/
namespace P3Cyl8NExact15u

open Set PackLean.Formal
open P3Cyl8NSupport15c P3Cyl8NMotion15c P3Cyl8NPlacement15p P3Cyl8NLower15r
open P3Cyl8NUpper15m
open scoped Pointwise

local notation "encode" => P3Cyl8NPlanar15l.encode

/-- The independently developed upper and lower files refer to exactly
the same solid, in plain and Euclidean coordinates respectively. -/
theorem upright_eq {P : Set E2} {L : ℝ} :
    UprightPrism L P = uprightPrism (encode '' P) L := by
  have he (q : E2) : encode q=WithLp.ofLp q := rfl
  have hxyz (q : E2) (t : ℝ) : horizontal q+t • vertical=xyz (WithLp.ofLp q) t := by
    ext i
    fin_cases i
    · change q 0+t*0=q 0; ring
    · change q 1+t*0=q 1; ring
    · change 0+t*1=t; ring
  simp only [he]
  ext z
  rw [uprightPrism_euclidean]
  constructor
  · rintro ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩
    exact ⟨q,hq,t,abs_le.mpr ht,(hxyz q t).symm⟩
  · rintro ⟨q,hq,t,ht,rfl⟩
    exact ⟨(q,t),⟨hq,abs_le.mp ht⟩,hxyz q t⟩

theorem fitsTwoAt_of_fitsRefl {P : Set E2} {L s : ℝ} (hs : 0 ≤ s)
    (h : FitsRefl (UprightPrism L P) cube 2 s) : FitsTwoAt L (s/2) P := by
  obtain ⟨g,_,hf,hd⟩ := h
  have hF (j : Fin 2) : FitsAt L (s/2) P (g j) := by
    intro q hq i
    exact PackLean.NS5L.abs_le_of_mem_smul_cube hs (hf j ⟨q,hq,rfl⟩) i
  exact ⟨g 0,g 1,hF 0,hF 1,hd 0 1 (by decide)⟩

noncomputable def edge (L K : ℝ) : ℝ := max (2*min L K) L

theorem edge_short {L K : ℝ} (hL : 0 ≤ L) (h : L ≤ K) : edge L K=2*L := by
  unfold edge
  rw [min_eq_left h,max_eq_left (by linarith only [hL])]

theorem edge_middle {L K : ℝ} (h : K ≤ L) (h' : L ≤ 2*K) : edge L K=2*K := by
  unfold edge
  rw [min_eq_right h,max_eq_left h']

theorem edge_long {L K : ℝ} (h : K ≤ L) (h' : 2*K ≤ L) : edge L K=L := by
  unfold edge
  rw [min_eq_right h,max_eq_right h']

/-- Proper placements attain the edge, even when a planar witness is
reflected: 15m reverses the axial sign in that lift. -/
theorem fits_exact_edge {P : Set E2} {W K L : ℝ}
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) (hKpos : 0<K) (hL : 0<L) (hWL : W ≤ L) :
    Fits (UprightPrism L P) cube 2 (edge L K) := by
  obtain ⟨hs,hm,hl,_⟩ := upper_transfer_from_planar_minima hKpos hW hK
  rw [upright_eq]
  rcases le_total L K with h | h
  · rw [edge_short hL.le h]
    exact hs L hL hWL
  · rcases le_total L (2*K) with h' | h'
    · rw [edge_middle h h']
      exact hm L h'
    · rw [edge_long h h']
      exact hl L h'

/-- Exact optimal cube edge for two pieces through the length threshold,
both under proper rotations and with reflections allowed. -/
theorem two_copy_exact_minima {P : Set E2} {W K L : ℝ}
    (hP : ∀ q ∈ P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q ∈ P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' P) w} W)
    (hK : PlanarLeast P K) (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hL : 0<L) (hWL : W ≤ L) (hT : L ≤ PackLean.TS1.cyl8LongThreshold 1) :
    IsMinEdge (UprightPrism L P) cube 2 (edge L K) ∧
      IsMinEdgeRefl (UprightPrism L P) cube 2 (edge L K) := by
  have hF := fits_exact_edge hW hK (by linarith only [hKlo]) hL hWL
  have hE : 0 ≤ edge L K := hL.le.trans (le_max_right _ _)
  have hLow (s : ℝ) (hs : 0 ≤ s) (hf : FitsRefl (UprightPrism L P) cube 2 s) : edge L K ≤ s := by
    have hh := two_copy_lower_regimes hP hBall hC hClosed hK hKlo hKhi hL hT
      (fitsTwoAt_of_fitsRefl hs hf)
    unfold edge
    linarith only [hh]
  exact ⟨⟨⟨hE,hF⟩,fun s hs => hLow s hs.1 hs.2.fitsRefl⟩,
    ⟨⟨hE,hF.fitsRefl⟩,fun s hs => hLow s hs.1 hs.2⟩⟩

#print axioms upright_eq
#print axioms fitsTwoAt_of_fitsRefl
#print axioms fits_exact_edge
#print axioms two_copy_exact_minima

end P3Cyl8NExact15u
