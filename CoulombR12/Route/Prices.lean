import CoulombR12.Route.Admit
import CoulombR12.Route.Section

/-! Apply the two density majorants only to the selected pair. Integrable forces for all other coordinates may depend on the frozen data. -/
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

lemma ref_finite (j : 0 < R) (a T : ℝ) (m : Measure R3) [IsProbabilityMeasure m] :
    IsFiniteMeasure (FreePin.ref a T R m) := by
  have := Fork.velocity_finite j
  unfold FreePin.ref
  infer_instance

theorem dominated {μ μ₂ μ' μ₂' : Measure RoughPin} [SFinite μ₂'] [SFinite μ']
    (h : μ ≤ A • μ') (f : μ₂ ≤ A • μ₂') (S : Set (RoughPin × RoughPin)) :
    (μ.prod μ₂) S ≤ A*A*(μ'.prod μ₂') S := by
  have u := Measure.le_iff'.mp (Measure.prod_mono h f) S
  rwa [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,smul_apply,smul_eq_mul] at u

def stable (g : (V → RoughPin) → RoughVertexForces V (-a) T) (i j : V) :=
  ∀ p e, g (replace i j p e) = g p

omit [Fintype V] in
theorem restricted (i j : V) (p : V → RoughPin) (h : MeasurableSet E) :
    MeasurableSet (replace i j p ⁻¹' E) :=
  h.preimage ((measurable_replace i j).comp (measurable_const.prodMk measurable_id))

def budget (B : RoughSpatialField) (a T D R : ℝ) (C : ℝ) :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ m n : Measure R3,
    IsProbabilityMeasure m → IsProbabilityMeasure n → ∀ U, MeasurableSet U →
    Branch.Admits B a T D R p U →
    ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) U ≤
      ENNReal.ofReal (C * p^(0.01:ℝ))

namespace Frame
variable (d : Frame V a T)

def change (g : RoughVertexForces V (-a) T) : Frame V a T := {d with g}

def paid (g : (V → RoughPin) → RoughVertexForces V (-a) T) (E : Set (V → RoughPin))
    (x y i j : V) (R D η : ℝ) :=
  ∀ p ∈ E, valid a T R (p i) ∧ valid a T R (p j) ∧ (d.change (g p)).Meet p x y D η

omit [∀ x, IsFiniteMeasure (ν x)] in
theorem pair {C : ℝ} (pp : 0 < η) (pu : η ≤ 1) (j₀ : 0 < R)
    (u : budget d.B a T D R C) (chain : d.Chain i j x y)
    (l : ν i ≤ A • FreePin.ref a T R m) (r : ν j ≤ A • FreePin.ref a T R n)
    (st : stable g i j) (me : MeasurableSet E) (b : d.paid g E x y i j R D η) (q : V → RoughPin) :
    ((ν i).prod (ν j)) (replace i j q ⁻¹' E) ≤ A*A*ENNReal.ofReal (C*η^(0.01:ℝ)) := by
  have := ref_finite j₀ a T m
  have := ref_finite j₀ a T n
  refine (dominated l r (replace i j q ⁻¹' E)).trans (mul_le_mul_right ?_ _)
  rcases (replace i j q ⁻¹' E).eq_empty_or_nonempty with h|h
  · rw [h,measure_empty]; exact bot_le
  have c₁ : (d.change (g q)).Chain i j x y := ⟨chain.two,chain.tail,chain.before,chain.after⟩
  refine u η pp pu m n inferInstance inferInstance _ (restricted i j q me)
    ((d.change (g q)).admits q c₁ h ?_)
  intro e he
  have a₁ := b (replace i j q e) he
  rw [left,right (d.distinct chain),st] at a₁
  exact a₁

end Frame

end
end CoulombR12.Route
