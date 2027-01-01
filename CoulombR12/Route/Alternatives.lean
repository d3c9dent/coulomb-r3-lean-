import CoulombR12.Route.Scale

/-! Two analytic alternatives for a short path. Both apply on every fiber for its off-path pins, and the choice of alternative is independent of all actual dates and velocities. -/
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

def price (ν : V → Measure RoughPin) (c : Sym2 V) (E : Set (V → RoughPin)) (N : ℝ) :=
  let z := d.free c
  ∀ fixed, Measure.pi (fun x : Subtype z => ν x.val) (roughPinSection z fixed E) ≤
    ENNReal.ofReal (gain N)

theorem paired (e : d.B = Window.canonical P) (s₀ : Scale P a D R L K r₀ C N)
    (size : chordCycleLen d.G c' ≤ 300) (hi : d.free c' i) (hj : d.free c' j)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (l : ν i ≤ major L r₀ N • FreePin.ref a T R m)
    (r : ν j ≤ major L r₀ N • FreePin.ref a T R n)
    (st : stable g i j) (me : MeasurableSet E)
    (chain : d.Chain i j x y) (u : d.paid g E x y i j R D (wide N)) :
    d.price ν c' E N := by
  have ff : Fits d.B a T D R L K r₀ N := by rw [e]; exact s₀.same
  exact d.single s₀.rad s₀.cap s₀.large ff s₀.pos le_rfl hi hj
    (d.free_size _ size) m₀ chain l r st me u

theorem opposing (e : d.B = Window.canonical P) (s₀ : Scale P a D R L K r₀ C N)
    (size : chordCycleLen d.G s(x,y) ≤ 300)
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (l : ν x ≤ major L r₀ N • FreePin.ref a T R m)
    (r : ν y ≤ major L r₀ N • FreePin.ref a T R n)
    (st : stable g x y) (me : MeasurableSet E)
    (b : d.across s(x,y) x y) (u : d.tests g E x y R D (wide N))
    (f : ∀ p ∈ E, ∀ i ∈ d.inside s(x,y), (g p).force i = 0) :
    d.price ν s(x,y) E N := by
  obtain ⟨i,j,v,hv,h⟩ := b
  refine d.twin e s₀.rad s₀.cap s₀.large s₀.dual s₀.pos le_rfl s₀.time i j
    (d.free_size _ size) m₀ h l r st me ?_
  intro p hp
  have t := u p hp
  have g₁ : (d.change (g p)).g.force v = 0 := f p hp v hv
  have k : P.M*T+((d.change (g p)).impulse v).cost ≤ D := by
    rw [(d.change (g p)).no_impulse g₁,add_zero]
    exact s₀.sp
  exact ⟨t.support x i,t.support y j,t.early x i,t.early y j,
    f p hp _ i.1,f p hp _ j.1,k,k,t.speed v hv,t.speed v hv,t.hit⟩

end Frame

end
end CoulombR12.Route
