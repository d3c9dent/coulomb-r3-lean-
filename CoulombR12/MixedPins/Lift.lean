import CoulombR12.MixedPins.Auxiliary

/-! The weak time disintegration dominates the original laws and leaves each mark intact. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I : Type} [DecidableEq I] {tag : I → Prop} {i j : I} {s S : Finset I}
    {ν : I → Measure RoughPin} {ρ : I → Measure R3}
    {a T R D K N ζ L C : ℝ} {t : I → ℝ} {p q : I → RoughPin}
    {w : I → (I → RoughPin) → ℝ≥0∞} {rank : I → ℕ}
    {f : (I → RoughPin) → ℝ≥0∞} {E : Set (I → RoughPin)} {z : ℝ≥0∞}
variable [∀ i, SigmaFinite (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]

theorem lift (hp : 0 < R)
    (d : ∀ i ∈ S, ¬tag i → ν i ≤ ENNReal.ofReal D • FreePin.ref a T R (ρ i)) :
    splits ν (clock tag a T D) (inside tag ν R ρ) (put tag S a T) S := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total hp).trans_lt ENNReal.ofReal_lt_top⟩
  have _ : ∀ i, SigmaFinite (inside tag ν R ρ i) := inner_sigma hp tag
  intro i hi g mg
  rw [lintegral_prod (fun u => g (put tag S a T i u)) (mg.comp (put_meas tag S a T i)).aemeasurable]
  by_cases p : tag i
  · simp [clock,inside,put,p]
  refine (lintegral_mono' (d i hi p) (le_refl g)).trans ?_
  rw [clock,ite_eq_right p,lintegral_smul_measure,lintegral_smul_measure,FreePin.ref,
    lintegral_prod g mg.aemeasurable]
  apply le_of_eq
  apply congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal D • x)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have m : Measurable (fun u => g (put tag S a T i (t,u))) :=
    mg.comp ((put_meas tag S a T i).comp (measurable_const.prodMk measurable_id))
  rw [inside,ite_eq_right p,lintegral_prod _ m.aemeasurable,lintegral_dirac]
  simp only [put,hi,p,not_false_eq_true,and_self,↓reduceIte,clamp,
    min_eq_left ht.2,max_eq_right ht.1]

end
end CoulombR12.MixedPins
