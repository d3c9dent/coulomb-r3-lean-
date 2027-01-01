import CoulombR12.AdjacentDetails.Cover
import CoulombR12.AdjacentDetails.Dyadic

/-! Summed adjacent-gap estimate on the original integration domain, including the coincident-time diagonal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AdjacentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CycleBox CycleTime CycleSpeed
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k o l w : V}
    {D C d Y u r s h b P : ℝ} {K : Set PhasePoint} {Z : V → Motion}
    {p q J x : V → ℝ} {G : Set (V → ℝ)}

theorem adjacent_sum (a : Ready c K Z p q J D C G) (v : Limit c q J x D C Y)
    (ij : j ≠ i) (ki : k ≠ i) (kj : k ≠ j)
    (ol : o ≠ l) (ow : o ≠ w) (lw : l ≠ w)
    (sl : speed c x i = x l * x o) (sw : speed c x j = x w * x o)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j) :
    CycleSum.bill c K Z p q G ≤ ENNReal.ofReal
      (Y * (8 * Real.sqrt (x l*x w)*rest x o l w *
        min (1/x o) (min (x l) (x w)/(x k*x (c.after k))))) := by
  have h := dyadic a v ij ki kj ol ow lw sl sw lo hi (bins c G k C D)
    (fun _ => a.meas.inter ((CycleSum.high_m ..).inter (CycleSum.on_m ..)))
    (fun _ => inter_subset_left) (fun _ _ h => h.2.1) (fun _ _ h => h.2.2)
  unfold CycleSum.bill score at h ⊢
  rw [MeasureTheory.setLIntegral_congr (cover a k)]
  exact h

end
end CoulombR12.AdjacentDetails
