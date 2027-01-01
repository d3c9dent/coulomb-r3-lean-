import CoulombR12.MarginalExample.Average

/-! Total variation tends to zero while the quadratic velocity test against the singular force has discrepancy tending to one. -/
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

def perturb (P : Measure Pair) (ν : ℝ → Measure Pair) (r : ℝ) :=
  mix (r^2) P (symmetrize (ν r))

variable {ν : ℝ → Measure Pair} [IsProbabilityMeasure P] [∀ r, IsProbabilityMeasure (ν r)]

lemma small : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r h j
  exact ⟨h,le_of_lt j⟩

lemma finite_size (p : symmetric P) (ν : ℝ → Measure Pair) [∀ r, IsProbabilityMeasure (ν r)]
    (h : r ∈ Ioc (0:ℝ) 1) :
    IsProbabilityMeasure (perturb P ν r) ∧ symmetric (perturb P ν r) ∧
      tv (perturb P ν r) P ≤ r^2 := by
  have := prob_half (ν r)
  exact ⟨prob (square h),symm p (swap_inv _) _,variation (square h)⟩

/-- Any smoothing of each atom inside a ball of radius o(r), reflected
to preserve exchange symmetry, gives the same discrepancy. -/
theorem limits (p : symmetric P) (l : Integrable H P) (m : ‖e‖ = 1)
    (u : Supported e ν) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), IsProbabilityMeasure (perturb P ν r) ∧
      symmetric (perturb P ν r) ∧ Integrable H (perturb P ν r)) ∧
    Tendsto (fun r => tv (perturb P ν r) P) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun r => (∫ z, H z ∂perturb P ν r) - (∫ z, H z ∂P)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have t : Tendsto (fun r : ℝ => r^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have q : ContinuousAt (fun r : ℝ => r^2) 0 := by fun_prop
    simpa using q.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  refine ⟨?_,?_,?_⟩
  · filter_upwards [small,uniform m u zero_lt_one] with r h k
    have q := finite_size p ν h
    exact ⟨q.1,q.2.1,(l.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((half_int k.1).1.smul_measure ENNReal.ofReal_ne_top)⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    · filter_upwards [small] with r h
      have := (finite_size p ν h).1
      exact CoulombR3.Section4.Marginal.tv_nn _ _
    exact small.mono fun _ h => (finite_size p ν h).2.2
  have h := (averaged m u).sub (t.mul_const (∫ z, H z ∂P))
  rw [zero_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [small,uniform m u zero_lt_one] with r q v
  dsimp only [perturb]
  rw [integrate (square q) l (half_int v.1).1]
  ring

end
end CoulombR12.MarginalExample
