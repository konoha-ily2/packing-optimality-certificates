import p4_extra_piece_gap_verified_1217_astra

/-! P4 LB1 5q: apply the extra-piece centre bound to actual isometric
copies of a body containing a ball. The erosion is part of the proof:
each enclosing half-space shifts inward by the inball radius. -/

namespace P4ExtraPieceGap
open scoped InnerProductSpace Pointwise

/-- If at least d+3 copies of a set containing a radius-r ball are packed
into a regular d-simplex of inradius a, then a/r exceeds the relaxed
extra-piece threshold. No convexity of the packed set is needed. -/
theorem regular_simplex_extra_piece_inball_packing {d n : ℕ} {a r : ℝ}
    (hd : 2 ≤ d) (hn : d+2 < n) (hr : 0 < r)
    (v : Fin (d+1) → EuclideanSpace ℝ (Fin d))
    (hv : P4SimplexWalls.Gram d v)
    (K : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hin : Metric.closedBall z r ⊆ K)
    (hfit : ∀ i, g i '' K ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K))) :
    1+2/(d:ℝ)+1/(2*(d:ℝ)*(1+2*(d:ℝ)^2)) < a/r := by
  have hdpN : 0 < d := by omega
  have hdp : (0:ℝ) < d := by exact_mod_cast hdpN
  have hvnorm (j : Fin (d+1)) : ‖-v j‖=1 := by
    rw [norm_neg]
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (v j)]
  obtain ⟨hsep,hwalls⟩ := P4PackingInballs.packing_inball_centers hin hr.le g hfit hdis
    (fun j => -v j) (fun _ => a) hvnorm (fun _ hx => hx)
  let i₀ : Fin n := ⟨0,by omega⟩
  let S := (d:ℝ)*(a-r)
  have he : S/(d:ℝ)=a-r := by
    dsimp only [S]
    field_simp
  have hw (i : Fin n) (j : Fin (d+1)) : -⟪v j,g i z⟫_ℝ ≤ S/(d:ℝ) := by
    rw [he,← inner_neg_left]
    exact hwalls i j
  have hS : 0 ≤ S := P4SimplexWalls.wall_scale_nonneg hdpN hv (g i₀ z) (hw i₀)
  have hq (i : Fin n) : g i z ∈ S • convexHull ℝ (Set.range v) :=
    (P4SimplexWalls.euclidean_mem_nonneg_scaled_convexHull_iff_walls
      hdpN hv hS (g i z)).2 (hw i)
  have hb := regular_simplex_extra_piece_centres hd hn hr hS v
    (fun i => g i z) hv.1 hv.2 hq (by simpa only [dist_eq_norm] using hsep)
  have hb' : (2+1/(2*(1+2*(d:ℝ)^2)))*r/(d:ℝ) < a-r :=
    (div_lt_iff₀ hdp).2 (by simpa only [S,mul_comm] using hb)
  apply (lt_div_iff₀ hr).2
  have hp : 0 < 1+2*(d:ℝ)^2 := by positivity
  have hEq : (1+2/(d:ℝ)+1/(2*(d:ℝ)*(1+2*(d:ℝ)^2)))*r =
      r+(2+1/(2*(1+2*(d:ℝ)^2)))*r/(d:ℝ) := by
    field_simp [hdp.ne',hp.ne']; ring
  rw [hEq]
  linarith only [hb']

end P4ExtraPieceGap

#print axioms P4ExtraPieceGap.regular_simplex_extra_piece_inball_packing
