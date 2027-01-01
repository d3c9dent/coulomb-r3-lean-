import CoulombR12.Route.Input

/-! Hard edge following the ordinary pin, on the actual array of incident forces. -/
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

namespace Pulses
variable {d} (U : Pulses d C N)

def interiorLaw (ν : V → Measure RoughPin) (c : Sym2 V) :=
  ∀ i j, roughChild d.G d.tree d.root U.H i j → d.free c j →
    Jump.invariant (roughInteriorLaw (roughDelta N) T (ν j))

omit [∀ x, IsFiniteMeasure (ν x)] in
theorem on_path (a : U.live ν) (c : Sym2 V) : U.interiorLaw ν c :=
  fun i j h _ => a i j h

theorem jump (z : d.B = Window.canonical P) (l : d.edge o i) (r : d.edge i j)
    (v : d.ordinary U.H i) (w : U.H.Adj i j) (b : Jump.Fits P a C D R L K r₀ N)
    (comp : Jump.Compatible G N) (big : 1 ≤ K)
    (size : chordCycleLen d.G c₀ ≤ 300) (hi : d.free c₀ i) (hj : d.free c₀ j)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (l₁ : ν i ≤ major L r₀ N • FreePin.ref a T R m)
    (r₁ : ν j ≤ major L r₀ N • FreePin.ref a T R n)
    (i₀ : U.interiorLaw ν c₀) (me : MeasurableSet E)
    (t : ∀ p ∈ E, d.recorded G U.forces c₀ p j o C D R N)
    (good : ∀ p ∈ E, p j ∈ U.valid j) : d.price ν c₀ E N := by
  have h : roughChild d.G d.tree d.root U.H i j := ⟨r.1,r.2,w⟩
  refine d.jump_path (U.change z l r v w) b comp big size hi hj m₀ l₁ r₁
    (i₀ i j h hj) (U.meas j) me t ?_
  intro p u k
  obtain ⟨s,e⟩ := t _ u
  exact U.input (zero_lt_one.trans_le b.1.cp) h (good p u) k.v k.last (e.pin _ hj).2.2.1

end Pulses
end Frame

end
end CoulombR12.Route
