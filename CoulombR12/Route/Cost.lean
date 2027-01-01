import CoulombR12.Route.Story

/-! All discrete choices pay the same gain at the original exponents, before the fifth root. -/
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

theorem oriented (z : d.B = Window.canonical P) (b : Ready P a C D R L K r₀ ℓ κ N)
    (comp : Jump.Compatible G N) (size : chordCycleLen d.G c₀ ≤ 300)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free c₀ i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (rot : U.interiorLaw ν c₀)
    (me : MeasurableSet E) (r : U.stories G c₀ E x y D R ℓ κ)
    (l : x ∈ d.inside c₀) (w : y ∈ d.inside c₀)
    (u : d.choice U.H c₀ x y) : d.price ν c₀ E N := by
  rcases u with ⟨i,j,hi,hj,k,t,g⟩ | ⟨i,u,v,hi,hx,i₁,x₁⟩ | ⟨v,j,t⟩
  · have s : stable U.forces i j := d.stable_pins U.H U.F U.int U.meas k t
    refine d.paired z b.ordinary size hi hj m₀ (dom i hi) (dom j hj) s me g ?_
    intro p hp
    obtain ⟨s,m⟩ := r _ hp
    exact ⟨(m.trail.pin i hi).1,(m.trail.pin j hj).1,
      (d.change (U.forces p)).standard z m.trail l w b.ordinary.rough⟩
  · refine U.jump z u v i₁ x₁ b.fit comp b.ordinary.cap size hi hx m₀ (dom _ hi)
      (dom _ hx) rot me (U.admitted r) ?_
    intro p hp
    obtain ⟨s,m⟩ := r _ hp
    exact m.admissible x hx
  exact (U.exit z t).integral b comp size t.other t.diff m₀ (dom x t.tip)
    (dom j t.other) (roughIncident_inputs d.G d.tree d.root U.H U.F U.int U.meas).2.1
    me (U.admitted r) (U.remain (zero_lt_one.trans_le b.fit.1.cp) t r)

theorem cost (z : d.B = Window.canonical P) (b : Ready P a C D R L K r₀ ℓ κ N)
    (comp : Jump.Compatible G N) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (rot : U.interiorLaw ν s(x,y))
    (xy : x ≠ y) (non : ¬d.G.Adj x y) (one : d.Sparse U.H s(x,y))
    (me : MeasurableSet E) (r : U.stories G s(x,y) E x y D R ℓ κ) :
    d.price ν s(x,y) E N := by
  obtain ⟨hx,hy⟩ := d.ends xy non
  rcases d.choose one xy non with h|h
  · exact U.oriented z b comp size m₀ dom rot me r hx hy h
  exact U.oriented z b comp size m₀ dom rot me (U.reverse r) hy hx h

end Pulses
end Frame

end
end CoulombR12.Route
