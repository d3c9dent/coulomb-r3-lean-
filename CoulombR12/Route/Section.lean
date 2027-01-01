import CoulombR12.Route.Product
import CoulombR3.Section2.RoughPinSections

/-! Bound an arbitrary section on at most k free coordinates. Frozen coordinates contribute one, even if the ambient tree has many more vertices. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)] {M c : ℝ≥0∞}
    {E : Set (V → RoughPin)} {p q : V → RoughPin}
variable {free : V → Prop} [DecidablePred free] {k : ℕ}

omit [DecidableEq V] in
theorem partial_product (h : 1 ≤ M) (n : Fintype.card (Subtype free) ≤ k)
    (b : ∀ x, ν x univ ≤ if free x then M else 1) :
    Measure.pi ν univ ≤ M^k := by
  rw [Measure.pi_univ]
  refine (Finset.prod_le_prod (s:=Finset.univ) (fun x _ => b x)).trans ?_
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one]
  rw [Fintype.card_subtype] at n
  exact pow_le_pow_right₀ h n

theorem section_pair (hi : free i) (hj : free j) (e : i ≠ j) (m : MeasurableSet E)
    (big : 1 ≤ M) (b : ∀ x, ν x univ ≤ M) (n : Fintype.card (Subtype free) ≤ k)
    (u : ∀ q, ((ν i).prod (ν j)) (replace i j q ⁻¹' E) ≤ c)
    (fixed : {x // ¬ free x} → RoughPin) :
    Measure.pi (fun x : Subtype free => ν x.val) (roughPinSection free fixed E) ≤ c * M^k := by
  let μ x := if h : free x then ν x else Measure.dirac (fixed ⟨x,h⟩)
  have : ∀ x, IsFiniteMeasure (μ x) := by
    intro x
    unfold μ; split <;> infer_instance
  have f₁ : μ i = ν i := dite_eq_left hi
  have f₂ : μ j = ν j := dite_eq_left hj
  have a := split_pair μ e
  rw [←roughPi_apply_fixed ν free fixed m,←a.measure_preimage m.nullMeasurableSet]
  refine (Fork.rows (m.preimage a.measurable) MeasurableSet.univ (fun _ _ => trivial)
    (c:=c) ?_).trans (mul_le_mul_right (partial_product big n ?_) c)
  · intro q _
    rw [f₁,f₂]
    exact u q
  intro x
  by_cases xh : free x
  · rw [ite_eq_left xh]
    unfold rest
    split
    · simpa using big
    simpa [μ,xh] using b x
  simp [rest,μ,xh,show ¬(x=i ∨ x=j) by rintro (rfl|rfl) <;> contradiction]


end
end CoulombR12.Route
