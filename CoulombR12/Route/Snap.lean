import CoulombR12.Route.SignedTest

/-! The snapshot set is measurable on the original array of signed pins, including its time coordinate and the changes of the incident forces. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

variable {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)] {c' : Sym2 V} {H : SimpleGraph V}

namespace Frame
variable (d : Frame V a T)

open Probe
attribute [local irreducible] Density.move Force.go
variable {G : Gate P} {s₀ : ℝ} {H₀ : Force T} {Z : ℝ → R3} {X : ℝ → PhasePoint}
    {π : RoughPin → Force T}
variable {c₀ : Sym2 V}


def snap (g : (V → RoughPin) → RoughVertexForces V (-a) T) (i v y : V) (N : ℝ) :=
  {p | let t := (Density.clip d.reg.origin.2 (p i).1).val
       let h := d.change (g p)
       dist (h.run p v t).1 (h.run p y t).1 ≤ N^Jump.snapExp}

theorem at_pin (z : d.B = Window.canonical P) (b : (p i).1 ∈ Icc 0 T) :
    p ∈ d.snap g i v y N ↔ (d.change (g p)).snapshot P v y p N (p i).1 := by
  simp only [snap,mem_ofPred_eq,Density.clip_eq _ b,snapshot,position]
  rw [(d.change (g p)).path_eq z _ _ b,(d.change (g p)).path_eq z _ _ b]

theorem snap_meas (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (i v y : V) (N : ℝ) : MeasurableSet (d.snap g i v y N) := by
  let t (p : V → RoughPin) := (Density.clip d.reg.origin.2 (p i).1).val
  have ht : Measurable t := (continuous_subtypeVal.comp (Density.clip_cont
    d.reg.origin.2)).measurable.comp (measurable_pi_apply i).fst
  have b (p : V → RoughPin) : t p ∈ Icc (-a) T := Icc_subset_Icc d.reg.origin.1 le_rfl
    (Density.clip d.reg.origin.2 (p i).1).property
  have e (x : V) : Measurable fun p => (d.change (g p)).run p x (t p) :=
    d.B.pulse_flow_measurable (g:=fun p => (g p).force x) (hg x)
      (fun p => (g p).integrable x) measurable_const ht (fun _ => d.reg.origin) b
      (rough_pulse_phase_measurable d.G d.tree d.root g hg d.B d.reg.origin ∅ id
        (fun _ => d.α) (fun y => measurable_pi_apply y) (fun _ => measurable_const) x)
  exact measurableSet_le ((e v).fst.dist (e y).fst) measurable_const

end Frame

end
end CoulombR12.Route
