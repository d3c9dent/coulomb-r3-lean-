import CoulombR12.Route.Story

/-! Freezing unobserved pins does not change the actual trajectory or any of the tests on the same admitting prefix. -/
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

variable {ℓ κ Q : ℝ} {f : ℝ → ℝ}

namespace Pulses
variable {d} (U : Pulses d C N)

theorem projected (r : U.stories G c₀ E x y D R ℓ κ)
    (hx : x ∈ d.inside c₀) (hy : y ∈ d.inside c₀) :
    U.stories G c₀ (d.liftSet c₀ E) x y D R ℓ κ := by
  intro p hp
  obtain ⟨q,hq,f⟩ := Tree.trajectories (e:=c₀) U.local_forces hp d.B d.reg.origin d.α
  obtain ⟨s,w⟩ := r q hq
  let b := d.change (U.forces p)
  let g := d.change (U.forces q)
  have eq (v) (hv : v ∈ d.inside c₀) : b.run p v = g.run q v := funext (f v hv).2.2
  have ini (v) (hv : v ∈ d.inside c₀) : b.initial p v = g.initial q v := by
    rw [←b.origin,←g.origin,eq v hv]
  have path (v) (hv : v ∈ d.inside c₀) : b.path P p v = g.path P q v := by
    have m : b.impulse v = g.impulse v := b.impulse_eq (f v hv).2.1
    funext t; rw [Frame.path,Frame.path,m,ini v hv]
  have pos (v) (hv : v ∈ d.inside c₀) : b.position P p v = g.position P q v := by
    unfold position; rw [path v hv]
  refine ⟨s,⟨w.trail.interval,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i h
    rw [(f i h.1).1]
    exact w.trail.pin i h
  · intro i h
    change b.Bound p i D
    unfold Bound
    rw [eq i h]
    exact w.trail.speed i h
  · intro i h
    rw [ini i h]
    exact w.trail.initial i h
  · intro i h j m z u
    rw [path i h,pos j m]
    exact w.trail.launch i h j m z u
  · rw [pos x hx,pos y hy]
    exact w.trail.hit
  · intro i h
    rw [(f i h.1).1]
    exact w.admissible i h
  intro v j l a t k
  rw [(f j t.1).1] at k
  unfold thin snapshot
  rw [pos v (d.inside_parent l t),pos j t.1]
  exact w.pair v j l a t k

end Pulses
end Frame

end
end CoulombR12.Route
