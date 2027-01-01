import CoulombR12.Route.Two

/-! Fubini bound for an arbitrary pair. Integrating against independent dummy Dirac coordinates allows the residual product to keep the original vertex type. -/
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

lemma boxes (ν : V → Measure RoughPin) (e : i ≠ j) (S : V → Set RoughPin) :
    (∏ x, rest ν i j x (if x=i ∨ x=j then univ else S x)) *
      (ν i (S i) * ν j (S j)) = ∏ x, ν x (S x) := by
  let f := fun x => rest ν i j x (if x=i ∨ x=j then univ else S x)
  let g := fun x => ν x (S x)
  have a : i ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have b : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨e.symm,Finset.mem_univ _⟩
  have d : ∏ x ∈ (Finset.univ.erase i).erase j, f x =
      ∏ x ∈ (Finset.univ.erase i).erase j, g x := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have l := Finset.ne_of_mem_erase hx
    have r := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    simp [f,g,rest,l,r]
  change (∏ x, f x) * (g i*g j) = ∏ x, g x
  rw [←Finset.prod_erase_mul _ f a,←Finset.prod_erase_mul _ g a,
    ←Finset.prod_erase_mul _ f b,←Finset.prod_erase_mul _ g b,d,
    show f i = 1 by simp [f,rest],show f j = 1 by simp [f,rest],mul_one,mul_one]
  ac_rfl

theorem split_pair (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)] (e : i ≠ j) :
    MeasurePreserving (fun z : (V → RoughPin) × RoughPin × RoughPin => replace i j z.1 z.2)
      ((Measure.pi (rest ν i j)).prod ((ν i).prod (ν j))) (Measure.pi ν) := by
  refine ⟨measurable_replace i j,(Measure.pi_eq ?_).symm⟩
  intro S h
  rw [Measure.map_apply (measurable_replace i j) (.univ_pi h),rectangle e,Measure.prod_prod,
    Measure.prod_prod,Measure.pi_pi]
  exact boxes ν e S

theorem pair_bound (e : i ≠ j) (m : MeasurableSet E)
    (big : 1 ≤ M) (b : ∀ x, ν x univ ≤ M)
    (u : ∀ q, ((ν i).prod (ν j)) (replace i j q ⁻¹' E) ≤ c) :
    Measure.pi ν E ≤ c * M^Fintype.card V := by
  have a := split_pair ν e
  rw [←a.measure_preimage m.nullMeasurableSet]
  refine (Fork.rows (m.preimage a.measurable) MeasurableSet.univ (fun _ _ => trivial)
    (fun q _ => u q)).trans (mul_le_mul_right ?_ c)
  rw [Measure.pi_univ]
  have t (x : V) : rest ν i j x univ ≤ M := by
    unfold rest
    split
    · simpa using big
    exact b x
  simpa using Finset.prod_le_prod (s:=Finset.univ) fun x _ => t x


end
end CoulombR12.Route
