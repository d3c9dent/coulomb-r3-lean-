import CoulombR12.CycleTrace.Forest

/-! One squared transition, with no finiteness assumption on the product measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag TreeVolume
set_option linter.unusedSectionVars false
variable {V X : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {s : Finset V} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

variable [Nonempty X] {K : V → X × X → ℝ≥0∞}

def hs (μ : Measure X) (A : X × X → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ y, A (x,y)^2 ∂μ ∂μ

lemma Contract.square (h : Contract μ K) (c : Circuit V) (ne : j ≠ i) :
    (∫⁻ z, part c K (rest i j) z * K i (z i,z (c.after i)) ^ 2 ∂Measure.pi (fun _ => μ)) ≤
      hs μ (K i) := by
  let f := fun z : V → X => K i (z i,z (c.after i)) ^ 2 * part c K (rest i j) z
  have m : Measurable f :=
    (((h.meas i).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply _))).pow_const _).mul
      (h.me c _)
  refine le_trans (b:=∫⁻ z, f z ∂Measure.pi (fun _ => μ))
    (le_of_eq (lintegral_congr fun z => mul_comm _ _)) ?_
  let z := Classical.arbitrary (V → X)
  have a := Finset.mem_erase.mpr ⟨c.after_ne i,Finset.mem_univ _⟩
  rw [lintegral_eq_lmarginal_univ z,lmarginal_erase _ m (Finset.mem_univ i)]
  refine lintegral_mono fun x => ?_
  rw [lmarginal_erase _ m a]
  refine lintegral_mono fun y => ?_
  exact (h.trim c ne (update (update z i x) (c.after i) y)).trans_eq
    (by simp [update_of_ne (c.after_ne i).symm])

omit [SigmaFinite μ] [Nonempty X] in
lemma schwarz {f g w : X → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g) (mw : Measurable w) :
    (∫⁻ x, w x * (f x * g x) ∂μ)^2 ≤
      (∫⁻ x, w x * f x ^ 2 ∂μ) * (∫⁻ x, w x * g x ^ 2 ∂μ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity w)
    (show Real.HolderConjugate 2 2 by constructor <;> norm_num) mf.aemeasurable mg.aemeasurable
  have a := pow_le_pow_left' h 2
  rw [mul_pow,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast,
    show 1/(2:ℝ) * (↑(2:ℕ)) = 1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one,
    lintegral_withDensity_eq_lintegral_mul μ mw (mf.mul mg),
    lintegral_withDensity_eq_lintegral_mul μ mw (mf.pow_const (2:ℝ)),
    lintegral_withDensity_eq_lintegral_mul μ mw (mg.pow_const (2:ℝ))] at a
  simpa only [Pi.mul_apply,ENNReal.rpow_two] using a

end
end CoulombR12.CycleTrace
