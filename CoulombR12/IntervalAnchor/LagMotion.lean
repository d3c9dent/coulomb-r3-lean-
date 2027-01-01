import CoulombR3.Section3.LagMotion
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.CoarseBlend
import CoulombR12.IntervalAnchor.KickResidual

/-! Generalization of the indicated arguments of CoulombR3.Section3.LagMotion to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Lag
open Section1 Section2 SimpleGraph TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : CoulombR12.IntervalBackground} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}
open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

def moveOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (t : ℝ) (z : PhasePoint) :=
  (L.flow (Kick.zeroOnInterval B) (g:=fun _ => 0) integrableOn_zero).atPhase z (rootTimeOnInterval B t)

lemma move_atOnInterval (ht : t ∈ Kick.spanOnInterval B) (Z : PhasePoint) :
    moveOnInterval B L t Z =
    (L.flow (Kick.zeroOnInterval B) (g:=fun _ => 0) integrableOn_zero).atPhase Z t := by
  unfold moveOnInterval rootTimeOnInterval
  rw [projIcc_of_mem _ ht]

end
end CoulombR3.Section3.Lag
