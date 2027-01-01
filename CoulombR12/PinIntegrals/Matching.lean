import CoulombR12.PinIntegrals.Forest

/-! The matching, small first moments, full central moments, exterior tails and neighbor integrals on the same two histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.PinIntegrals
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PinEstimates
open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open Moments Marks
open CoulombR3.Section2.Particles
open Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (common pin both charge regularAt touching edge synchronized pathIntegral)
variable {Q : GroupSystem n} {l : ℕ} {J' : Pins.Request n}
    {a b' K : ℝ} {C₁ : ℝ} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {L : Finset (Sym2 H.verts)} {i : Sym2 H.verts}
    {cal : Calibration B}

theorem forest (x : Lane cal u r Λ d M l P)
    (p : Bounds cal u r l k M a b' H hn hc hc' J J' τ)
    (sl : J.slot = l) (sl' : J'.slot = l) :
    Forest cal u r l M H hn hc hc' J J' τ := by
  intro F hF out eq S
  have each (j) (hj : j ∈ F) :=
    p.forest j (hF hj) (by simpa only [sl] using (out j hj).1)
      (by simpa only [sl'] using (out j hj).2)
      (show matched B u (Scales.params r l) (labels hn hc j) ↔ matched B u (Scales.params r l) (labels hn hc' j) from by
        have v := Set.ext_iff.mp eq j
        simpa only [matchingSet,Set.mem_ofPred_eq,hj,true_and,matched] using v)
  refine ⟨matching x hn hc F,?_,?_⟩
  · rintro j ⟨hj,no⟩
    exact (each j hj).1 fun m => no ⟨hj,m⟩
  · intro j hj
    exact (each j hj.1).2 hj.2

end
end CoulombR12.PinIntegrals
