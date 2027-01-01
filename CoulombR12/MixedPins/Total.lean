import CoulombR12.MixedPins.Split

/-! Multiply the conditional prices and the masses of the outer time laws. -/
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

variable [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (τ i)] [∀ i, SigmaFinite (η i)]

theorem integrate (m : Measurable f) (h : ∀ i, Measurable (d i))
    (sub : splits ν τ η d S) (base : I → Y)
    (off : ∀ t q, equal S p q → equal S p (fixed d t q))
    (active : ∀ q, equal S p q → f q ≠ 0 → q ∈ E ∧ f q ≤ z * ∏ i ∈ S, w i q)
    (price : ∀ t, Bounds (fixed d t ⁻¹' E) S rank (fun i => w i ∘ fixed d t) η c) :
    lmarginal ν S f p ≤ z * ∏ i ∈ S, (c i * τ i univ) := by
  have b := expand m h (fun i => (base i,p i)) sub
  have v : equal S p (decode d (fun i => (base i,p i))) := off base p (fun _ _ => rfl)
  rw [two h m,lmarginal_congr ν f v] at b
  have cost (t : I → Y) :
      lmarginal η S (f ∘ fixed d t) p ≤ z * ∏ i ∈ S, c i :=
    fold (price t) (m.comp (fixed_meas h t)) Finset.Subset.rfl
      (fun q e => active _ (off t q e))
  refine b.trans ((lmarginal_mono (μ:=τ) (s:=S) (g:=fun _ => z * ∏ i ∈ S, c i)
    cost base).trans_eq ?_)
  unfold lmarginal
  rw [lintegral_const,Measure.pi_univ,Finset.prod_mul_distrib,←mul_assoc,
    ←Finset.prod_attach S (fun i => τ i univ)]
  rfl

end
end CoulombR12.MixedPins
