import CoulombR12.Route.Physical
import CoulombR12.Tree.Packed

/-! Discharge the short-path premise in the packing argument for every chord without incident very large weights, retaining only the stated shear, speed, hit and support conditions. -/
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


def Payable (ν : V → Measure RoughPin) (E : Set (V → RoughPin)) (c : Sym2 V) (N : ℝ) :=
  ∀ S ⊆ E, IsCompact S →
    Tree.Sections d.G d.tree d.root ν S c (ENNReal.ofReal (N^(-Tree.reserve)))

include bF in
theorem ordinary_path (e : d.B = Window.canonical P)
    (s₀ : Scale P a D R L K r₀ ((1+a)*C) N) (cn : 0 ≤ C)
    (xy : x ≠ y) (b : ¬d.G.Adj x y) (size : chordCycleLen d.G s(x,y) ≤ 300)
    (clear : d.quiet H s(x,y))
    (m₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (dom : ∀ i, d.free s(x,y) i → ν i ≤ major L r₀ N • FreePin.ref a T R (μ i))
    (u : d.physical C N (d.incident H F mF) E x y R D (C*Route.coarse N)) :
    d.Payable ν E s(x,y) N := by
  have ap : 0 ≤ a := neg_nonpos.mp d.reg.origin.1
  have j : C*Route.coarse N ≤ wide N := by
    have cp : 0 ≤ Route.coarse N := Real.rpow_nonneg (zero_le_one.trans s₀.large) _
    exact le_trans (mul_le_mul_of_nonneg_right (show C ≤ (1+a)*C by nlinarith) cp) s₀.weak
  have h := d.transfer s₀ cn xy b u j
  exact fun _ k m => d.project H F mF bF e s₀ xy b size clear m₀ dom m (fun p hp => h p (k hp))

end Frame

end
end CoulombR12.Route
