import CoulombR12.Route.Stem

/-! Exact replay of an ordinary edge followed by a hard edge. Both initial phases are tied to the signed recursion. -/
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

def inserted (P : Density T) (p : V → RoughPin) (o i : V) :=
  Probe.origin (d.path P p o) (p i).2.1 (p i).1 (p i).2.2

theorem enter (e : d.B = Window.canonical P) (l : d.edge o i) (p : V → RoughPin)
    (u : (p i).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (f : d.g.force i = (Jump.reverse (π (p j))).g) :
    d.path P p i t = (Jump.reverse (π (p j))).go P (p i).1 t (d.inserted P p o i) := by
  rw [d.walk e l p u ht,d.impulse_eq f]
  rfl

theorem replay (e : d.B = Window.canonical P) (l : d.edge o i) (r : d.edge i j)
    (p : V → RoughPin) (u : (p i).1 ∈ Icc 0 T) (q : (p j).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (f : d.g.force i = (Jump.reverse (π (p j))).g) (k : d.g.force j = (π (p j)).g) :
    d.path P p j t = Jump.output P π (p j) (p i).1 (d.inserted P p o i) t := by
  rw [d.walk e r p q ht,d.impulse_eq k,Probe.origin,Fork.base,d.enter e l p u q f]
  unfold Jump.output Jump.input
  congr 1
  exact Prod.ext (add_zero _) rfl

lemma origin_first (e : d.B = Window.canonical P) (l : d.edge o i)
    (u : (p i).1 ∈ Icc 0 T) (f : d.g.force i = (Jump.reverse (π (p j))).g) :
    (Jump.reverse (π (p j))).go P (p i).1 0 (d.inserted P p o i) = d.initial p i := by
  rw [← d.enter e l p u (left_mem_Icc.mpr d.reg.origin.2) f,d.start_at e]

end Frame


end
end CoulombR12.Route
