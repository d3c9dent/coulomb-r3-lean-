import CoulombR12.Route.Cost
import CoulombR12.Route.Projected

/-! The very large incident weight case of the short path bound. It applies to arbitrary compact subevents and to a specified subtree disjoint from the selected pins. -/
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

theorem incident_path (z : d.B = Window.canonical P) (b : Ready P a C D R L K r₀ ℓ κ N)
    (comp : Jump.Compatible G N) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (rot : U.interiorLaw ν s(x,y))
    (xy : x ≠ y) (non : ¬d.G.Adj x y) (one : d.Sparse U.H s(x,y))
    (r : U.stories G s(x,y) E x y D R ℓ κ) : d.Payable ν E s(x,y) N := by
  intro S sub k
  obtain ⟨hx,hy⟩ := d.ends xy non
  have m : U.stories G s(x,y) S x y D R ℓ κ := fun p h => r p (sub h)
  have fee := U.cost z b comp size m₀ dom rot xy non one
    (d.lift_meas k) (U.projected m hx hy)
  exact fun fixed => (fee fixed).trans (ENNReal.ofReal_le_ofReal (weaker b.ordinary.large))

theorem fixed (z : d.B = Window.canonical P) (b : Ready P a C D R L K r₀ ℓ κ N)
    (comp : Jump.Compatible G N) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (rot : U.interiorLaw ν s(x,y))
    (xy : x ≠ y) (non : ¬d.G.Adj x y) (one : d.Sparse U.H s(x,y))
    (me : MeasurableSet E) (r : U.stories G s(x,y) E x y D R ℓ κ)
    (active : V → Prop) [DecidablePred active] (avoid : ∀ i, d.free s(x,y) i → active i)
    (fixed : {x // ¬active x} → RoughPin) :
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active fixed E) ≤
      ENNReal.ofReal (gain N) * ENNReal.ofReal K^Fintype.card V := by
  let ξ (x : V) := if h : active x then ν x else Measure.dirac (fixed ⟨x,h⟩)
  have : ∀ x, IsFiniteMeasure (ξ x) := by intro x; unfold ξ; split <;> infer_instance
  have k := one_le_ofReal b.ordinary.cap
  have bnd (v : V) : ξ v univ ≤ ENNReal.ofReal K := by
    unfold ξ; split
    · exact m₀ v
    · simpa using k
  have eq (i) (hi : d.free s(x,y) i) : ξ i = ν i := dite_eq_left (avoid i hi)
  have a₀ (i : V) (hi : d.free s(x,y) i) :
      ξ i ≤ major L r₀ N • FreePin.ref a T R (μ i) := by rw [eq _ hi]; exact dom _ hi
  have i₀ : U.interiorLaw ξ s(x,y) := by
    intro i j h a
    rw [eq j a]
    exact rot _ _ h a
  rw [←roughPi_apply_fixed ν active fixed me]
  exact d.full k bnd me (U.cost z b comp size bnd a₀ i₀ xy non one me r)

end Pulses
end Frame

end
end CoulombR12.Route
