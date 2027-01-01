import CoulombR12.MixedPins.Expand

/-! Bring all the conditioned auxiliary times outside the original marginal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I X : Type} [DecidableEq I] [MeasurableSpace X] {s S : Finset I}
    {ν : I → Measure X}
    {c : I → ℝ≥0∞} {w : I → (I → X) → ℝ≥0∞} {rank : I → ℕ} {p : I → X}
    {f : (I → X) → ℝ≥0∞} {E : Set (I → X)} {z : ℝ≥0∞} {j : I}
variable {Y : Type} [MeasurableSpace Y] {τ : I → Measure Y} {η : I → Measure X}
    {d : I → Y × X → X}

def fixed (d : I → Y × X → X) (t : I → Y) (p : I → X) := fun i => d i (t i,p i)

omit [DecidableEq I] in
lemma fixed_meas (h : ∀ i, Measurable (d i)) (t : I → Y) : Measurable (fixed d t) :=
  Measurable.of_eval fun i => (h i).comp (measurable_const.prodMk (measurable_pi_apply i))

variable [∀ i, SigmaFinite (τ i)] [∀ i, SigmaFinite (η i)]

lemma two (h : ∀ i, Measurable (d i)) (m : Measurable f) (t : I → Y) :
    lmarginal (fun i => (τ i).prod (η i)) s (f ∘ decode d) (fun i => (t i,p i)) =
      lmarginal τ s (fun t => lmarginal η s (f ∘ fixed d t) p) t := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Y X s
  let a := fun i => (t i,p i)
  let g : (s → Y × X) → ℝ≥0∞ := fun u => f (decode d (updateFinset a s u))
  have mg : Measurable g := (m.comp (decode_meas h)).comp measurable_updateFinset
  have j := (measurePreserving_arrowProdEquivProdArrow Y X s
    (fun i => τ i) (fun i => η i)).symm e
  change (∫⁻ u, g u ∂Measure.pi (fun i : s => (τ i).prod (η i))) = _
  rw [←j.lintegral_comp mg,lintegral_prod (fun a => g (e.symm a)) (mg.comp j.measurable).aemeasurable]
  unfold lmarginal
  refine lintegral_congr fun t' => lintegral_congr fun p' => ?_
  apply congrArg f
  funext i
  change d i (updateFinset a s (fun j => (t' j,p' j)) i) =
    d i (updateFinset t s t' i, updateFinset p s p' i)
  by_cases l : i ∈ s <;> simp [updateFinset_def,l,a]

end
end CoulombR12.MixedPins
