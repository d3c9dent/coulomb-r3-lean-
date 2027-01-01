import CoulombR12.MarginalExample.Limits

/-! Smoothing the two atoms on balls of radius o(r) preserves the discrepancy. -/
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

/-- The BBGKY example for a continuous compact density, with the degree
of smoothing quantified *after* the density and the unit direction.
A smooth compact symmetric probability density is a special case. -/
theorem smoothed [IsProbabilityMeasure (law f)] (p : symmetric (law f))
    (hc : Continuous f) (hs : HasCompactSupport f) (m : ‖e‖ = 1)
    (ν : ℝ → Measure Pair) [∀ r, IsProbabilityMeasure (ν r)] (s : ℝ → ℝ)
    (h : Tendsto (fun r => s r/r) (𝓝[>] (0:ℝ)) (𝓝 0))
    (l : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ z ∂ν r, z ∈ closedBall ((r • e,e),0) (s r)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), IsProbabilityMeasure (perturb (law f) ν r) ∧
      symmetric (perturb (law f) ν r) ∧ Integrable H (perturb (law f) ν r)) ∧
    Tendsto (fun r => tv (perturb (law f) ν r) (law f)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun r => (∫ z, H z ∂perturb (law f) ν r) - (∫ z, H z ∂law f))
      (𝓝[>] (0:ℝ)) (𝓝 1) :=
  limits p (integrable hc hs) m (support h (by simpa only [atom] using l))

end
end CoulombR12.MarginalExample
