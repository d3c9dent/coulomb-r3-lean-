import CoulombR12.MarginalExample.Smoothing

/-! Integrability and convergence of the rescaled singular pairing for arbitrary supported smoothing measures. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarginalExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
open PairTest (Pair gap ray shift test diff)
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}
    {f : Pair → ℝ}

variable {ν : ℝ → Measure Pair}

lemma integral_estimate [IsProbabilityMeasure Q] (rp : 0 < r)
    (k : ∀ᵐ z ∂Q, |r^2 * H z - 1| ≤ c) :
    Integrable H Q ∧ |r^2 * (∫ z, H z ∂Q) - 1| ≤ c := by
  have l : Integrable (fun z => r^2 * H z - 1) Q := by
    refine (integrable_const c).mono'
      (((measurable_const.mul H_m).sub measurable_const).aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using k
  have a : Integrable (fun z => r^2 * H z) Q := by
    exact (l.add (integrable_const (1:ℝ))).congr
      (Eventually.of_forall fun z => sub_add_cancel _ _)
  refine ⟨?_,?_⟩
  · have u := a.const_mul (r^2)⁻¹
    simpa only [inv_mul_cancel_left₀ (pow_ne_zero 2 rp.ne')] using u
  have e := norm_integral_le_integral_norm (μ:=Q) (fun z => r^2 * H z - 1)
  rw [integral_sub a (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,Real.norm_eq_abs] at e
  refine e.trans ?_
  have w := integral_mono_ae l.norm (integrable_const c)
    (show (fun z => ‖r^2*H z-1‖) ≤ᵐ[Q] (fun _ => c) from
      k.mono fun z hz => (Real.norm_eq_abs _).trans_le hz)
  simpa using w

lemma uniform [∀ r, IsProbabilityMeasure (ν r)] (m : ‖e‖ = 1)
    (u : Supported e ν) (cp : 0 < c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Integrable H (ν r) ∧ |r^2 * (∫ z, H z ∂ν r) - 1| ≤ c := by
  obtain ⟨b,bp,h⟩ := pointwise m cp
  filter_upwards [u b bp,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds bp)] with r k i j
  exact integral_estimate i (k.mono fun z hz => (h r ⟨i,j⟩ z hz).le)

theorem averaged [∀ r, IsProbabilityMeasure (ν r)] (m : ‖e‖ = 1)
    (u : Supported e ν) :
    Tendsto (fun r => r^2 * (∫ z, H z ∂symmetrize (ν r))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro b bp
  filter_upwards [uniform m u (half_pos bp)] with r h
  rw [Real.dist_eq,(half_int h.1).2]
  exact h.2.trans_lt (half_lt_self bp)

end
end CoulombR12.MarginalExample
