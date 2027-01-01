import CoulombR3.Section3.SpeedFlow
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.CoarseBlend
import CoulombR12.IntervalAnchor.KickResidual

/-! Generalization of the indicated arguments of CoulombR3.Section3.SpeedFlow to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : CoulombR12.IntervalBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

def start'OnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (s : Kick.spanOnInterval B) (z : PhasePoint) :=
  (L.flow s.property (g:=fun _ => 0) integrableOn_zero).atPhase z 0

def startOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (s : ℝ) (z : PhasePoint) :=
  start'OnInterval B L (rootTimeOnInterval B s) z

end
end CoulombR3.Section3.VelocityTest
