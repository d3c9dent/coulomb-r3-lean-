import CoulombR3.Section3.SpeedImpulse
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.RestoreIndividual

/-! Generalization of the indicated arguments of CoulombR3.Section3.SpeedImpulse to the whole interval.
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
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

def BoundOnInterval (B : CoulombR12.IntervalBackground) (P : GroupSystem n) (i₀ : Fin n) (x : ℝ) :=
  ∀ s ∈ Icc 0 P.t₁, ‖unpaidOnInterval B P i₀ s‖ ≤ x

lemma BoundOnInterval.nonnegOnInterval (h : BoundOnInterval B P i₀ x) (ph : Physical P) : 0 ≤ x :=
  (norm_nonneg _).trans (h _ ⟨le_rfl,ph.nn⟩)

end
end CoulombR3.Section3.VelocityTest
