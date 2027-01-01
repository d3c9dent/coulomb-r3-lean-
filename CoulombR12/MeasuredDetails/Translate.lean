import CoulombR12.MeasuredDetails.Launch

/-! Spatial offset and two absolute velocities with the measured time left free. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MeasuredDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

/-- Absolute parent position and velocity, time, displacement, and
absolute velocity of the other endpoint. -/
def relative (X : Sample) : Sample :=
  pin X.2.1 X.1.1 X.1.2 X.2.2.1 X.2.2.2

theorem relative_vol : MeasurePreserving relative volume volume := by
  let k : PhasePoint → RoughPin → RoughPin :=
    fun z p => (p.1,p.2.1,p.2.2-z.2)
  have h (z : PhasePoint) : MeasurePreserving (k z) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure R3)).prod (measurePreserving_sub_right volume z.2))
  exact (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product (g:=k)
    (by unfold uncurry k; fun_prop) (Eventually.of_forall fun z => (h z).map_eq)

def launched (P : Density T) (H : Force T) (o : Bool) (X : Sample) :=
  let e := (X.1.1 + X.2.2.1, X.2.2.2)
  let t := X.2.1
  if o then (H.go P t 0 e, P.move t 0 X.1) else (H.go P t 0 X.1, P.move t 0 e)

lemma dated {X : Sample} (h : X.2.1 ∈ Icc 0 T) :
    data P H o (relative X) = launched P H o X := by
  cases o
  · exact from_parent h
  · exact from_child h

structure Allowed (P : Density T) (H : Force T) (o : Bool) (K : Set PhasePoint)
    (d C p q Q : ℝ) (X : Sample) : Prop where
  time : X.2.1 ∈ Icc 0 T
  shift : ‖X.2.2.1‖ ≤ C*p
  delta : ‖X.2.2.2-X.1.2‖ ≤ C*Q
  first : (launched P H o X).1 ∈ K
  second : (launched P H o X).2 ∈ K
  visit : ∃ r ∈ Icc 0 T, d ≤ |r-X.2.1| ∧ gap P H 0 (launched P H o X) r ≤ q

lemma inputs {X : Sample} (h : Allowed P 0 o K d C p q Q X) :
    P.move X.2.1 0 X.1 ∈ K ∧ P.move X.2.1 0 (X.1.1+X.2.2.1,X.2.2.2) ∈ K := by
  cases o
  · simpa [launched] using And.intro h.first h.second
  · simpa [launched] using And.intro h.second h.first

end
end CoulombR12.MeasuredDetails
