import CoulombR12.Route.Alternatives

/-! Restore all coordinates outside a tested path, including any coordinates fixed to deterministic values. -/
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


theorem full (k : 1 ≤ M) (m₀ : ∀ x, ν x univ ≤ M) (me : MeasurableSet E)
    (u : d.price ν c' E N) :
    Measure.pi ν E ≤ ENNReal.ofReal (gain N) * M^Fintype.card V := by
  let f := d.free c'
  rw [roughPi_apply_sections ν f me]
  refine le_trans (b:=∫⁻ _ : {x // ¬ f x} → RoughPin, ENNReal.ofReal (gain N)
    ∂Measure.pi (fun x : {x // ¬ f x} => ν x)) (lintegral_mono fun x => u x) ?_
  rw [lintegral_const,Measure.pi_univ]
  refine mul_le_mul_right ?_ _
  have b : Fintype.card {x // ¬ f x} ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine le_trans ?_ (pow_le_pow_right₀ k b)
  simpa using Finset.prod_le_prod (s:=Finset.univ) (fun x : {x // ¬ f x} => fun _ => m₀ x)

end Frame

end
end CoulombR12.Route
