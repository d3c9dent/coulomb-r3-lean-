import CoulombR12.Route.Terminal

/-! An arbitrary measurable signed pin section is charged only on the interval where the free child was launched. -/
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

variable {μ₁ : Measure RoughPin} {S : Set RoughPin}
def fee (P : Density T) (D N : ℝ) :=
  Gate.amount P D (N ^ (-(0.001:ℝ))) (N^Jump.freeExp) (gain N) (N^Jump.testExp)

theorem lag_eq (n : 1 < N) : roughDelta N ^ 3 = N ^ (-(0.001:ℝ)) := by
  rw [show -(0.001:ℝ) = Jump.exponent * ↑(3:ℕ) by norm_num [Jump.exponent],
    Real.rpow_mul_natCast (zero_le_one.trans n.le)]
  rfl

theorem direct_cost (n : 1 < N) (dn : 0 ≤ D) (rp : 0 < R)
    (c : Jump.Compatible G N) (h : μ₁ ≤ A • FreePin.ref a T R m)
    (mx : Continuous X) (mz : Continuous Z) (z : Branch.Speed Z T D)
    (b : MeasurableSet S) (r : ∀ e ∈ S, e.1 ∈ Icc 0 T ∧ seen G X Z D N e) :
    μ₁ S ≤ A * fee P D N := by
  have h₀ : S ⊆ phys T := fun _ i => ⟨(r _ i).1,trivial⟩
  have j := (signed_one a T rp m) S
  rw [Measure.restrict_apply b,inter_eq_self_of_subset_left h₀] at j
  refine (h S).trans (mul_le_mul_right (j.trans ?_) _)
  have := Fork.law_finite T rp
  have u := Fork.insert_one T rp m
  rw [←u.measure_preimage b.nullMeasurableSet]
  refine le_trans (Fork.rows (b.preimage u.measurable) MeasurableSet.univ
    (fun _ _ => trivial) (c:=fee P D N) ?_) (by rw [measure_univ,mul_one])
  intro x _
  have o := zero_lt_one.trans n
  have small : N^Jump.freeExp ≤ roughDelta N ^ 3 := by
    rw [lag_eq n]
    exact Real.rpow_le_rpow_of_exponent_le n.le (by norm_num [Jump.freeExp])
  have y := G.total mx x mz z dn (Real.rpow_pos_of_pos o _) small rp (gain_pos o) c.2
  refine (measure_mono (t:=G.admitted X x Z D (roughDelta N ^ 3) (N^Jump.freeExp)) ?_).trans
    (y.trans_eq ?_)
  · intro e t
    exact (r (Fork.pin x e) t).2
  rw [c.1,lag_eq n]
  rfl

end Frame

end
end CoulombR12.Route
