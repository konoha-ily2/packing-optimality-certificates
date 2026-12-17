import PackLean.TS1.Cyl8CriticalCapacity
import PackLean.TS1.Cyl8CriticalNon8
import PackLean.TS1.Cyl8CriticalStack
import PackLean.TS1.Cyl8CriticalTriangle

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
noncomputable section

/-- Complete critical-height regular-prism capacity; allowing reflections does
not change it. -/
theorem cyl8_critical_regular_capacity {m n : ℕ} (hm : 3 ≤ m) :
    let L := (1+1/√2)*inr m
    let cap := if 8 ∣ m then 4 else 2
    (Fits (prism m L) cube n (2*L) ↔ n ≤ cap) ∧
    (FitsRefl (prism m L) cube n (2*L) ↔ n ≤ cap) := by
  dsimp only
  by_cases hd : 8 ∣ m
  · rw [ite_eq_left hd]
    obtain ⟨j,rfl⟩ := hd
    have hj : 0 < j := by omega
    have hr := cyl8_critical_prism_count (n := n) hj
    refine ⟨⟨fun h => hr.mp h.fitsRefl, ?_⟩, hr⟩
    intro hn
    exact FitsWith.of_le hn (cyl8_four (inr_pos (by omega))
      (fun _ => cyl8_prism_box hj) (fun _ => cyl8_prism_diag hj))
  · rw [ite_eq_right hd]
    have hf : Fits (prism m ((1+1/√2)*inr m)) cube 2 (2*((1+1/√2)*inr m)) := by
      by_cases h3 : m = 3
      · subst m
        exact cyl8_critical_prism_two_three
      · exact cyl8_critical_prism_two_ge_four (by omega)
    refine ⟨⟨fun h => cyl8_critical_non8_count hm hd h.fitsRefl, ?_⟩,
      ⟨cyl8_critical_non8_count hm hd, ?_⟩⟩
    · intro hn
      exact FitsWith.of_le hn hf
    · intro hn
      exact Fits.fitsRefl (FitsWith.of_le hn hf)

#print axioms cyl8_critical_regular_capacity
end
end PackLean.TS1

