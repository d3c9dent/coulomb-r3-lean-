import CoulombR12.Fan.Count
import CoulombR12.Fan.Tuples

/-! A deterministic admission rule. It includes all effective launch tests and enforces the closeness estimate only for one internal label. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

def left (e : FanEndpointPair) := e.clampedPhase e.left
def right (e : FanEndpointPair) := e.clampedPhase e.right

def admit (F : FlowData a T) (J : Set PhasePoint) (R d : ℝ) (n : ℕ)
    (e : FanEndpointPair) (k : ℕ) :=
  Endpoints F J e.time R d n (left e) (right e) ∧
    (k = 0 → volume.real (together e.time (scope n R) (left e) (right e)) ≤ allowance n)

def check (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ) (n : ℕ)
    (e : FanEndpointPair) : ∀ j, Set (Sample j)
  | 0 => ∅
  | k+1 => if admit F J R d n e k then path F J e.time ψ n (left e) (right e) k else ∅

namespace Input
variable (g : Input F J R d ψ n)
include g

lemma test_meas (e : FanEndpointPair) (k : ℕ) : MeasurableSet (check F J R d ψ n e k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ k =>
    rw [check]
    split
    · rename_i a
      exact g.path_meas a.1 k
    exact MeasurableSet.empty

lemma test_cost (e : FanEndpointPair) (k : ℕ) :
    (distn (Initial.law F.extended) k).real (check F J R d ψ n e k) ≤ unitPrice n (k+1) := by
  cases k with
  | zero =>
    rw [check,measureReal_empty]
    exact unitPrice_nn g.pos _
  | succ k =>
    rw [check]
    split
    · rename_i a
      exact g.probability a.1 k a.2
    rw [measureReal_empty]
    exact unitPrice_nn g.pos _

end Input

def test (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ) (e : FanEndpointPair)
    (W : FanWalk n) : Set (W.sampleLabels → PhasePoint) :=
  (fun y i => y (W.orderedLabels i)) ⁻¹' check F J R d ψ n e (W.nEdge-1)

namespace Input
variable (g : Input F J R d ψ n)
include g

lemma read (e : FanEndpointPair) (W : FanWalk n) : MeasurableSet (test F J R d ψ e W) :=
  (g.test_meas e _).preimage (Measurable.of_eval fun _ => measurable_pi_apply _)

lemma ordered (e : FanEndpointPair) (W : FanWalk n) :
    (samples F.extended (Fin n)).real ((fun y (i : W.sampleLabels) => y i.1) ⁻¹'
      test F J R d ψ e W) ≤ unitPrice n W.nEdge := by
  let f := fun (y : Sample n) i => y (W.orderedLabels i).1
  let G := check F J R d ψ n e (W.nEdge-1)
  have m : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have i : (samples F.extended (Fin n)).map f = distn (Initial.law F.extended) (W.nEdge-1) :=
    W.ordered_sample_law (trial F.extended n)
  change (samples F.extended (Fin n)).real (f ⁻¹' G) ≤ _
  rw [measureReal_def,←Measure.map_apply m (g.test_meas e _),i]
  exact (g.test_cost e (W.nEdge-1)).trans_eq (congrArg (unitPrice n) (by have := W.hn.1; omega))

end Input

end
end CoulombR12.Fan
