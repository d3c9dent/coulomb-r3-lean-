import CoulombR12.Route.Plain
import CoulombR12.Tree.Retain

/-! Conditions on the force-suppressed comparison which survive projection to the visible pins. Witnesses may depend on every pin. -/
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


structure Test (p : V → RoughPin) (x y : V) (R D η : ℝ) : Prop where
  support : ∀ i, d.free s(x,y) i → valid a T R (p i)
  early : ∀ i, d.free s(x,y) i → Permit (η^(0.01:ℝ)) (p i)
  speed : ∀ i ∈ d.inside s(x,y), d.Bound p i D
  hit : d.Meet p x y D η

def tests (g : (V → RoughPin) → RoughVertexForces V (-a) T) (E : Set (V → RoughPin))
    (x y : V) (R D η : ℝ) := ∀ p ∈ E, (d.change (g p)).Test p x y R D η

def liftSet (c : Sym2 V) (E : Set (V → RoughPin)) :=
  Tree.extend (Tree.visible d.G d.tree d.root c) E

theorem lift_meas (k : IsCompact E) : MeasurableSet (d.liftSet c' E) :=
  Tree.extend_meas _ k

theorem keep (xy : x ≠ y) (b : ¬d.G.Adj x y)
    (h : Tree.localForces d.G d.tree d.root g)
    (u : d.tests g E x y R D η) : d.tests g (d.liftSet s(x,y) E) x y R D η := by
  intro p hp
  obtain ⟨q,hq,f⟩ := Tree.trajectories (e:=s(x,y)) h hp d.B d.reg.origin d.α
  have k := u q hq
  have equal (v : V) (hv : v ∈ d.inside s(x,y)) :
      (d.change (g p)).run p v = (d.change (g q)).run q v := funext (f v hv).2.2
  have speed (v : V) (hv : v ∈ d.inside s(x,y)) : (d.change (g p)).Bound p v D := by
    unfold Bound
    rw [equal v hv]
    exact k.speed v hv
  obtain ⟨l,r⟩ := d.ends xy b
  refine ⟨?_,?_,speed,speed x l,speed y r,?_⟩
  · intro i hi; rw [(f i hi.1).1]; exact k.support i hi
  · intro i hi; rw [(f i hi.1).1]; exact k.early i hi
  rw [equal _ l,equal _ r]
  exact k.hit.2.2

end Frame

end
end CoulombR12.Route
