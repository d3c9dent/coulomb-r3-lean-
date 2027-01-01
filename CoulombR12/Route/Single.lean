import CoulombR12.Route.Prices
import CoulombR12.Route.Loss

/-! Part I for two ordinary translations on one directed branch, with any fixed complementary pins. The estimate holds before and after projection to a shorter list of coordinates. -/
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

def Fits (B : RoughSpatialField) (a T D R L K r₀ N : ℝ) :=
  ∃ C : ℝ, budget B a T D R C ∧
    ∀ η, 0 ≤ η → η ≤ wide N → major L r₀ N * major L r₀ N *
      ENNReal.ofReal (C*η^(0.01:ℝ))*ENNReal.ofReal K^300 ≤ ENNReal.ofReal (gain N)

theorem fits (reg : Tree.Regular B a T) (j : 0 < R) (dn : 0 ≤ D)
    (ln : 0 ≤ L) (kn : 0 ≤ K) (r₀ : ℝ) :
    ∀ᶠ N : ℝ in atTop, Fits B a T D R L K r₀ N := by
  obtain ⟨C,cp,h⟩ := Branch.same_branch reg j dn
  filter_upwards [both ln cp.le kn r₀] with N b
  exact ⟨C,h,b⟩

theorem one_le_ofReal (h : 1 ≤ K) : 1 ≤ ENNReal.ofReal K := by
  simpa using ENNReal.ofReal_le_ofReal h

namespace Frame
variable (d : Frame V a T)

theorem single (j₀ : 0 < R) (b : 1 ≤ K) (nN : 1 ≤ N)
    (f : Fits d.B a T D R L K r₀ N)
    (ep : 0 < η) (es : η ≤ wide N)
    (hi : free i) (hj : free j) (size : Fintype.card (Subtype free) ≤ 300)
    (a₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (chain : d.Chain i j x y)
    (l : ν i ≤ major L r₀ N • FreePin.ref a T R m)
    (r : ν j ≤ major L r₀ N • FreePin.ref a T R n)
    (st : stable g i j) (me : MeasurableSet E) (h : d.paid g E x y i j R D η)
    (fixed : {x // ¬ free x} → RoughPin) :
    Measure.pi (fun x : Subtype free => ν x.val) (roughPinSection free fixed E) ≤
      ENNReal.ofReal (gain N) := by
  obtain ⟨C,c,pay⟩ := f
  have u : η ≤ 1 := es.trans (Real.rpow_le_one_of_one_le_of_nonpos nN (by norm_num))
  exact (section_pair hi hj (d.distinct chain) me (one_le_ofReal b) a₀ size
    (d.pair ep u j₀ c chain l r st me h) fixed).trans (pay η ep.le es)

end Frame

end
end CoulombR12.Route
