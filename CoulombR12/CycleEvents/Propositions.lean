import CoulombR12.CycleEvents.Cost

/-! Propositions p:twolarge and p:nearanglecycle, with the original thresholds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleEvents
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Passages.Angles
open Returns (Weights)
open Initial (background)
open CommonStop (Study)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR3.Section3.Stop (Decay)
variable {n : ℕ} {a σ e : ℝ} {F : FlowData a σ} {W : Weights}
    {X : Set (State n)} (s : Study F W e)
set_option maxRecDepth 4096

def twoLarge : Restriction s := fun o x A => graphNullity A.coe = 1 ∨ largePair s o x A

def nearAngle : Restriction s := fun o x A => largeAngle s o x A

/-- The two-large-weights statement also holds if weights are read as
the graph weights used by the test, including all enlargements. -/
def graphPair : Restriction s := fun {n} o x A =>
  let w := Graph.sums (background F) s.A (labels o.hn (o.hc x)) (o.paths x).t₁
  ∃ h ∈ A.edgeSet, ∃ g ∈ A.edgeSet, h ≠ g ∧
    (n:ℝ)^μ₁ ≤ w h ∧ (n:ℝ)^μ₁ ≤ w g

/-- p:twolarge, including the union of (a) and (b). -/
theorem proposition_twolarge (o : Stops s) :
    Decay (probability s o (twoLarge s)) ∧
    Tendsto (probability s o (twoLarge s)) atTop (𝓝 0) :=
  estimate s o (twoLarge s)

theorem graph_weights (o : Stops s) :
    Decay (probability s o (graphPair s)) ∧
    Tendsto (probability s o (graphPair s)) atTop (𝓝 0) :=
  estimate s o (graphPair s)

/-- p:nearanglecycle. The mass and angle conditions both refer to the
same unmarked edge of the enlarged graph. -/
theorem proposition_nearanglecycle (o : Stops s) :
    Decay (probability s o (nearAngle s)) ∧
    Tendsto (probability s o (nearAngle s)) atTop (𝓝 0) :=
  estimate s o (nearAngle s)

end
end CoulombR12.CycleEvents
