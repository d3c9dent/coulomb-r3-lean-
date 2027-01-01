import CoulombR3.Section3.PlainCompact

/-! Borel majorants for weighted images under a measurement map. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restriction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3.FirstEquality (project_core)
variable {X Y : Type}
  [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A Borel function on the recorded variables. At every output it is bounded by
every common bound on that fibre. Only a null subset of the source is discarded. -/
theorem upper (μ : Measure X) [SFinite μ] {R : Set X} {F : X → Y} {f : X → ℝ≥0∞}
    (m : MeasurableSet R) (a : Measurable F) (h : Measurable f) :
    ∃ g : Y → ℝ≥0∞, Measurable g ∧
      (∀ᵐ x ∂μ, x ∈ R → f x ≤ g (F x)) ∧
      (∀ y c, (∀ x ∈ R, F x = y → f x ≤ c) → g y ≤ c) := by
  let t (q : ℚ) : ℝ≥0∞ := Real.toNNReal q
  let S (q) := R ∩ {x | t q < f x}
  have j (q) : MeasurableSet (S q) := m.inter (measurableSet_lt measurable_const h)
  choose T b c p using fun q => project_core μ (j q) a
  let G (q : ℚ) := (T q).indicator (fun _ => t q)
  refine ⟨fun y => ⨆ q, G q y,Measurable.iSup (f:=G) (fun q => measurable_const.indicator (b q)),?_,?_⟩
  · filter_upwards [ae_all_iff.mpr p] with x e hx
    by_contra! h
    obtain ⟨q,_,l,r⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    have v : F x ∈ T q := e q ⟨hx,r⟩
    exact l.not_ge (le_iSup_of_le q (by simp [G,v,t]))
  intro y z all
  apply iSup_le
  intro q
  by_cases e : y ∈ T q
  · obtain ⟨x,⟨l,r⟩,eq⟩ := c q e
    rw [show G q y = t q from indicator_of_mem e _]
    exact le_trans (le_of_lt r) (all x l eq)
  simp [G,e]

end
end CoulombR12.Restriction
