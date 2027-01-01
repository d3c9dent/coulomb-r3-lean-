import CoulombR12.ClampedField.Match

/-! R12 cycle:clamp including at the common pin, with the threshold for switching the smoothing off. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

lemma primitive {f : ℝ → R3} (hf : Continuous f) (σ t : ℝ) :
    HasDerivAt (fun s => ∫ r in σ..s, f r) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ _)) hf.continuousAt

lemma speed_deriv (σ t : ℝ) (u : R3) :
    HasDerivAt (fun r => P.speed a₀ y h σ r u)
      ((2:ℝ) • P.aroundPin a₀ y h σ t u) t :=
  ((primitive (P.around_cont a₀ y h σ u) σ t).const_smul (2:ℝ)).const_add u

lemma speed_cont (σ : ℝ) (u : R3) : Continuous (fun t => P.speed a₀ y h σ t u) :=
  continuous_iff_continuousAt.2 fun t => (P.speed_deriv a₀ y h σ t u).continuousAt

theorem clamp (σ : ℝ) (u : R3) :
    P.solution a₀ y h σ σ u = y ∧ P.speed a₀ y h σ σ u = u ∧
    ∀ t : ℝ, |t-σ| ≤ H →
      HasDerivAt (fun r => P.solution a₀ y h σ r u) (P.speed a₀ y h σ t u) t ∧
      HasDerivAt (fun r => P.speed a₀ y h σ r u)
        ((2/P.n) • cutoff (P.c*(P.p + P.q*|t-σ|)) (P.solution a₀ y h σ t u)) t := by
  refine ⟨by simp [solution],by simp [speed,rate],?_⟩
  intro t ht
  refine ⟨(primitive (P.speed_cont a₀ y h σ u) σ t).const_add _,?_⟩
  have a := P.speed_deriv a₀ y h σ t u
  rw [P.matched a₀ y h ht,smul_smul,←div_eq_mul_inv] at a
  exact a

theorem unclamped (ht : |t-σ| ≤ H) (u w : R3)
    (margin : 2*(P.c*(P.p+P.q*|t-σ|)) ≤ ‖w‖)
    (close : ‖P.solution a₀ y h σ t u - w‖ ≤ ‖w‖/2) :
    P.aroundPin a₀ y h σ t u = P.n⁻¹ • coulombK (P.solution a₀ y h σ t u) := by
  rw [P.matched a₀ y h ht]
  exact congrArg (fun z : R3 => P.n⁻¹ • z) (inactive (P.rad (abs_nonneg (t-σ))) margin close)

end Scale

end
end CoulombR12.ClampedField
