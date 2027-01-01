import CoulombR12.Route.Fixed

/-! Use the shear restriction, a velocity comparison error and the actual radius cap to discharge the signed-date hypothesis. The errors enter once. -/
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



def Bridge (C N : ℝ) (e : RoughPin) :=
  e.1 < 0 → ∃ q r : ℝ, |e.1| * q ≤ r ∧ r ≤ C*N^(-(1/5:ℝ)) ∧
    ‖e.2.2‖ ≤ q+C*N^(-(1/10:ℝ))

theorem signed_date (s₀ : Scale P a D R L K r₀ ((1+a)*C) N) (cn : 0 ≤ C)
    {t : RoughPin} (j : -a ≤ t.1) (h : Bridge C N t) : Permit (wide N^(0.01:ℝ)) t := by
  apply permit s₀
  intro s
  obtain ⟨q,r,y,w,u⟩ := h s
  have b : |t.1| ≤ a := by rw [abs_of_neg s]; linarith
  have m : N^(-(1/5:ℝ)) ≤ N^(-(1/10:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le s₀.large (by norm_num)
  have n := (zero_le_one.trans s₀.large)
  have f := mul_le_mul_of_nonneg_left m cn
  have l := mul_le_mul_of_nonneg_left u (abs_nonneg t.1)
  have g := mul_le_mul_of_nonneg_right b (show 0 ≤ C*N^(-(1/10:ℝ)) by positivity)
  linarith

namespace Frame
variable (d : Frame V a T)

def physical (C N : ℝ) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (E : Set (V → RoughPin)) (x y : V) (R D η : ℝ) :=
  ∀ p ∈ E,
    (∀ i, d.free s(x,y) i → valid a T R (p i) ∧ Bridge C N (p i)) ∧
    (∀ i ∈ d.inside s(x,y), (d.change (g p)).Bound p i D) ∧
    ∃ t ∈ Icc 0 T, ‖((d.change (g p)).run p x t).1 - ((d.change (g p)).run p y t).1‖ ≤ η

theorem transfer (s₀ : Scale P a D R L K r₀ ((1+a)*C) N) (cn : 0 ≤ C)
    (xy : x ≠ y) (b : ¬d.G.Adj x y)
    (u : d.physical C N g E x y R D η) (h : η ≤ wide N) :
    d.tests g E x y R D (wide N) := by
  obtain ⟨l,r⟩ := d.ends xy b
  intro p hp
  obtain ⟨w,k,t,ht,z⟩ := u p hp
  exact ⟨fun i hi => (w i hi).1,fun i hi =>
    signed_date s₀ cn (w i hi).1.1.1 (w i hi).2,k,k x l,k y r,t,ht,z.trans h⟩

end Frame

end
end CoulombR12.Route
