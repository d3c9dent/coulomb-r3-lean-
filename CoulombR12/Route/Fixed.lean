import CoulombR12.Route.Coarse
import CoulombR12.Route.Glue

/-! The fixed-subtree assertion in the force-suppressed case. Any pins outside the path can be fixed, even if they do not form a subtree. -/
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

variable (H : SimpleGraph V) (F : V → RoughPin → ℝ → R3)
  (mF : ∀ x p, IntegrableOn (F x p) (Icc (-a) T))
  (bF : ∀ x, Measurable (Function.uncurry (F x)))

include bF in
theorem fixed_outside (e : d.B = Window.canonical P) (s₀ : Scale P a D R L K r₀ C N)
    (xy : x ≠ y) (b : ¬d.G.Adj x y) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (clear : d.quiet H s(x,y))
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (me : MeasurableSet E)
    (u : d.tests (d.incident H F mF) E x y R D (wide N))
    (active : V → Prop) [DecidablePred active] (avoid : ∀ i, d.free s(x,y) i → active i)
    (fixed : {x // ¬active x} → RoughPin) :
    Measure.pi (fun i : Subtype active => ν i.val) (roughPinSection active fixed E) ≤
      ENNReal.ofReal (gain N) * ENNReal.ofReal K^Fintype.card V := by
  let κ (x : V) := if h : active x then ν x else Measure.dirac (fixed ⟨x,h⟩)
  have : ∀ x, IsFiniteMeasure (κ x) := by intro x; unfold κ; split <;> infer_instance
  have k := one_le_ofReal s₀.cap
  have bnd (v : V) : κ v univ ≤ ENNReal.ofReal K := by
    unfold κ; split
    · exact m₀ v
    · simpa using k
  have a₀ (i : V) (hi : d.free s(x,y) i) :
      κ i ≤ major L r₀ N • FreePin.ref a T R (μ i) := by
    unfold κ; rw [dite_eq_left (avoid i hi)]
    exact dom i hi
  rw [←roughPi_apply_fixed ν active fixed me]
  exact d.full k bnd me (d.coarse H F mF bF e s₀ xy b size clear bnd a₀ me u)

end Frame

end
end CoulombR12.Route
