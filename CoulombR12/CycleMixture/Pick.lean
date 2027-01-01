import CoulombR12.CycleMixture.Mix

/-! A measurable countable selection is integrated against the actual pin distribution once. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMixture
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I X Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    [MeasurableSpace Y] {i : I} {μ ν : I → Measure X} [∀ j, SigmaFinite (μ j)]
    [∀ j, SigmaFinite (ν j)] {ρ : Measure Y}
    {f g : Y × (I → X) → ℝ≥0∞} {K : ℝ≥0∞}
open CycleExchange
variable [Nonempty X] [SigmaFinite ρ] {p : ℝ≥0∞} {U : Set X}
  {φ : X → Y × (I → X) → ℝ≥0∞}

set_option linter.unusedSectionVars false
variable {ψ : X → Y × (I → X) → ℝ → ℝ≥0∞} {b : ℝ≥0∞}

def pick (i : I) (U : Set X) (ψ : X → Y × (I → X) → ℝ → ℝ≥0∞)
    (z : Y × (I → X)) (t : ℝ) :=
  if z.2 i ∈ U then ψ (z.2 i) z t else 0

lemma discrete {index : X → ℕ} (j : Measurable index)
    {f : ℕ → Y × (I → X) → ℝ → ℝ≥0∞} (m : ∀ l, Measurable (uncurry (f l))) :
    Measurable (fun z : X × ((Y × (I → X)) × ℝ) => f (index z.1) z.2.1 z.2.2) := by
  have a : Measurable (fun z : ℕ × ((Y × (I → X)) × ℝ) => f z.1 z.2.1 z.2.2) :=
    measurable_from_prod_countable_right m
  exact a.comp (f:=fun z : X × ((Y × (I → X)) × ℝ) => (index z.1,z.2))
    ((j.comp measurable_fst).prodMk measurable_snd)

variable (m : Measurable (fun z : X × ((Y × (I → X)) × ℝ) => ψ z.1 z.2.1 z.2.2))
    (u : MeasurableSet U)
include m u in
lemma pick_m : Measurable (uncurry (pick i U ψ)) := by
  have h : Measurable (fun z : (Y × (I → X)) × ℝ => (z.1.2 i,z)) :=
    ((measurable_pi_apply _).comp measurable_fst.snd).prodMk measurable_id
  exact Measurable.ite (((measurable_pi_apply i).comp measurable_fst.snd) u)
    (m.comp h) measurable_const

include m u in
theorem billed (free : ∀ q y x t, ψ q (y,update x i t) = ψ q (y,x))
    (same : ∀ j, j ≠ i → μ j = ν j) (norm : p * ν i univ = 1)
    (pay : ∀ q ∈ U, (∫⁻ z, ∫⁻ t, ψ q z t ∂volume ∂ρ.prod (Measure.pi ν)) ≤ K)
    (h : μ i U ≤ b) :
    (∫⁻ z, ∫⁻ t, pick i U ψ z t ∂volume ∂ρ.prod (Measure.pi μ)) ≤ p * (K * b) := by
  let f := fun q z => ∫⁻ t, ψ q z t
  have j : Measurable (uncurry f) := by
    have h : Measurable (fun z : (X × (Y × (I → X))) × ℝ => (z.1.1,z.1.2,z.2)) := by fun_prop
    exact (m.comp h).lintegral_prod_right'
  have skip (q) : skips i (f q) := by
    intro y x t
    dsimp only [f]
    rw [free]
  refine le_trans (le_of_eq ?_) ((charge j skip same norm u pay).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)))
  apply lintegral_congr
  intro z
  by_cases h : z.2 i ∈ U <;> simp [pick,h,f]

end
end CoulombR12.CycleMixture
