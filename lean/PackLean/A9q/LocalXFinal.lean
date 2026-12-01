import PackLean.A9q.LocalXHLoc
import PackLean.A9q.LocalXFacts

/-!
# A9q stage 4: `HLocX` from the two kernel runs (the statement with the runs as hypotheses)

Design: `plan/A9q_dodintet_eq_design.md` §10.5.  `hlocX_of_runs`: the kernel results of the two wide K tubes
(`LocalXK.localA_okM`, `localB_okM`, written by `lean/tools/a9q/gen_local_kl.lean`) give `FarX.HLocX`.  The
hypotheses are discharged in `A9q/LocalXDone.lean` (which imports the kernel files).
-/

namespace PackLean.A9q.LocalXFinal

open PackLean.A9q.LocalX

theorem hlocX_of_runs (hA : tubeRunM PL PL.tA candsA DA facesA = (true, nleavesA))
    (hB : tubeRunM PL PL.tB candsB DB facesB = (true, nleavesB)) : PackLean.A9q.FarX.HLocX :=
  PackLean.A9q.LocalXHLoc.hlocX_of (DA := DA) (DB := DB) (cA := candsA) (cB := candsB) (fA := facesA) (fB := facesB)
    bridge_ok chkA chkB (by decide) (by decide) (by rw [hA]) (by rw [hB])

#assert_std_axioms PackLean.A9q.LocalXFinal.hlocX_of_runs

end PackLean.A9q.LocalXFinal
