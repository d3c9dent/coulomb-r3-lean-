import CoulombR12.LimitDetails.Norm

/-! Compute the exact finite-sample bias in the potential energy and combine it with the covariance bound, including the one-particle sample. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LimitDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Quadratic (assign confined assign_l2)
open CoulombR3.Section4.Averages (copies sample_ae expected_cell deviation_int cut)
open CoulombR3.Section4.Matching (dyadic scale deviation)
open scoped RealInnerProductSpace Interval
variable {n j : ℕ} {a T R C p : ℝ} {G : FlowData a T} {B : IntervalBackground}
    {ρ : Measure PhasePoint}
set_option linter.unusedSectionVars false

open Energy
open CoulombR3.Section4.Energy (ke kin pot initial Second)
variable {t : ℝ} {x : State n}

open ProbabilityTheory
open CoulombR3.Section4.Energy (pot_m)

/-- The deterministic bias is present even for N = 1, where the potential
sum is empty. No diagonal term is inserted. -/
theorem potential_identity (B : IntervalBackground) (n : ℕ) [NeZero n] :
    (∫ x, (pot x-potF B 0)^2 ∂samples B (Fin n)) =
      variance pot (samples B (Fin n)) + (potF B 0/n)^2 := by
  have s := pot_l2 B n
  have u : MemLp (fun x => pot x - potF B 0) 2 (samples B (Fin n)) :=
    s.sub (memLp_const _)
  have a := variance_eq_sub u
  rw [variance_sub_const s.aestronglyMeasurable,
    integral_sub (s.integrable (by norm_num)) (integrable_const _),integral_const,
    probReal_univ,one_smul,pot_expectation] at a
  simp only [Pi.pow_apply] at a
  rw [a]
  ring

theorem potential (B : IntervalBackground) (n : ℕ) [NeZero n] :
    eLpNorm (fun x => pot x - potF B 0) 2 (samples B (Fin n)) ≤
      ENNReal.ofReal (Real.sqrt (momentCap B 2+(potF B 0)^2) * (n:ℝ)^(-(1/2:ℝ))) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have k : MemLp (fun x => pot x - potF B 0) 2 (samples B (Fin n)) :=
    (pot_l2 B n).sub (memLp_const _)
  have p := zero_lt_one.trans_le np
  have l : 0 ≤ momentCap B 2 := zero_le_one.trans (cap_one ..)
  rw [Real.rpow_neg p.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv,
    ← Real.sqrt_div (by positivity)]
  refine second ((pot_m n).sub measurable_const) ⟨k.integrable_sq,?_⟩
  rw [potential_identity,add_div,div_pow]
  exact add_le_add (pot_var B n) (div_le_div_of_nonneg_left (sq_nonneg _) p
    (by rw [sq];exact le_mul_of_one_le_right p.le np))

end
end CoulombR12.LimitDetails
