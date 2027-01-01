import CoulombR12.Route.Alternatives

/-! R12, p:rough, short path with no incident very large weight. The probability law can be non-normalized and the hard forces away from the path are not suppressed. -/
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
theorem coarse (e : d.B = Window.canonical P) (s₀ : Scale P a D R L K r₀ C N)
    (xy : x ≠ y) (b : ¬d.G.Adj x y) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (clear : d.quiet H s(x,y))
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (me : MeasurableSet E)
    (u : d.tests (d.incident H F mF) E x y R D (wide N)) :
    d.price ν s(x,y) E N := by
  have st (i j : V) (hi : d.free s(x,y) i) (hj : d.free s(x,y) j) :=
    d.stable_pins H F mF bF (d.quiet_pin clear hi) (d.quiet_pin clear hj)
  rcases d.select xy b with ⟨i,j,hi,hj,chain⟩ | ⟨i,j,hi,hj,chain⟩ | layer
  · refine d.paired e s₀ size hi hj m₀ (dom i hi) (dom j hj) (st _ _ hi hj) me chain ?_
    intro p hp
    exact ⟨(u p hp).support i hi,(u p hp).support j hj,(u p hp).hit⟩
  · refine d.paired e s₀ size hi hj m₀ (dom i hi) (dom j hj) (st _ _ hi hj) me chain ?_
    intro p hp
    exact ⟨(u p hp).support i hi,(u p hp).support j hj,
      (d.change (d.incident H F mF p)).flip (u p hp).hit⟩
  exact d.opposing e s₀ size m₀ (dom x layer.1) (dom y layer.2.1)
    (st _ _ layer.1 layer.2.1) me layer u (fun p _ i h => d.unforced H F mF clear p h)

include bF in
theorem project (e : d.B = Window.canonical P) (s₀ : Scale P a D R L K r₀ C N)
    (xy : x ≠ y) (b : ¬d.G.Adj x y) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (clear : d.quiet H s(x,y))
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (me : IsCompact E)
    (u : d.tests (d.incident H F mF) E x y R D (wide N)) :
    Tree.Sections d.G d.tree d.root ν E s(x,y) (ENNReal.ofReal (N^(-Tree.reserve))) := by
  have z := d.keep xy b (d.localized H F mF bF) u
  have fee := d.coarse H F mF bF e s₀ xy b size clear m₀ dom (d.lift_meas me) z
  exact fun fixed => (fee fixed).trans (ENNReal.ofReal_le_ofReal (weaker s₀.large))

end Frame

end
end CoulombR12.Route
