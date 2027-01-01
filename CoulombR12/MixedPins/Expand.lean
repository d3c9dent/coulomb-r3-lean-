import CoulombR12.MixedPins.Section

/-! Introduce one auxiliary time for each variable and dominate the original marginal. -/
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

def decode (d : I → Y × X → X) (a : I → Y × X) (i : I) := d i (a i)

omit [DecidableEq I] in
lemma decode_meas (h : ∀ i, Measurable (d i)) : Measurable (decode d) :=
  Measurable.of_eval fun i => (h i).comp (measurable_pi_apply i)

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma decode_update (a : I → Y × X) (j : I) (u : Y × X) :
    decode d (update a j u) = update (decode d a) j (d j u) := by
  ext i
  by_cases h : i = j
  · subst i
    simp [decode]
  simp [decode,h]

def splits (ν : I → Measure X) (τ : I → Measure Y) (η : I → Measure X)
    (d : I → Y × X → X) (s : Finset I) :=
  ∀ j ∈ s, ∀ g : X → ℝ≥0∞, Measurable g →
    (∫⁻ x, g x ∂ν j) ≤ ∫⁻ u, g (d j u) ∂(τ j).prod (η j)

variable [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (τ i)] [∀ i, SigmaFinite (η i)]

lemma expand (m : Measurable f) (h : ∀ i, Measurable (d i)) (a : I → Y × X)
    (t : splits ν τ η d s) :
    lmarginal ν s f (decode d a) ≤
      lmarginal (fun i => (τ i).prod (η i)) s (f ∘ decode d) a := by
  have b : ∀ i, SigmaFinite ((τ i).prod (η i)) := fun _ => inferInstance
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j s u ih =>
    rw [lmarginal_insert f m u,lmarginal_insert _ (m.comp (decode_meas h)) u]
    apply le_trans (t j (Finset.mem_insert_self _ _) _
      ((m.lmarginal ν (s:=s)).comp (measurable_update _)))
    apply lintegral_mono
    intro z
    have k := ih (update a j z) (fun i v => t i (Finset.mem_insert_of_mem v))
    rw [decode_update] at k
    exact k

end
end CoulombR12.MixedPins
