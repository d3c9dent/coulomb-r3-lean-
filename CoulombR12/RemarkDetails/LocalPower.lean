import CoulombR12.SingularMoment.Radial

/-! The exponent in the discussion of previous work. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RemarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
variable {T R d γ : ℝ}

/-- The comparison of the exponents in the literature discussion
requires a positive denominator. This equivalence retains the sign
information, without silently inferring it from an upper bound. -/
theorem exponent (h : γ < (19 - Real.sqrt 265)/16) :
    (3:ℝ)/2 < 6/(3+2*γ) ↔ 0 < 3+2*γ := by
  constructor
  · intro b
    by_contra! hn
    have := div_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 6) hn
    linarith
  exact fun d => CoulombR3.Section4.Singularity.criterion d h

/-- For every exponent in the stated L^p range the local Coulomb
obstruction follows. No restriction on γ occurs in the mean-field proof. -/
theorem local_power (h : γ < (19 - Real.sqrt 265)/16) :
    6/(3+2*γ) < 1 ∨
      ((3:ℝ)/2 < 6/(3+2*γ) ∧
        ∀ r : ℝ, 0 < r → ¬IntegrableOn
          (fun x : R3 => ‖coulombK x‖ ^ (6/(3+2*γ))) (ball 0 r)) := by
  by_cases d : 0 < 3+2*γ
  · exact Or.inr ⟨(exponent h).mpr d,fun _ hr => (SingularMoment.obstruction hr h d).2⟩
  exact Or.inl ((div_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 6)
    (le_of_not_gt d)).trans_lt zero_lt_one)

theorem positive_exponent (h : γ < (19 - Real.sqrt 265)/16)
    (p : 0 < 6/(3+2*γ)) : (3:ℝ)/2 < 6/(3+2*γ) := by
  apply (exponent h).mpr
  by_contra! hn
  exact p.not_ge (div_nonpos_of_nonneg_of_nonpos (by norm_num) hn)

end
end CoulombR12.RemarkDetails
