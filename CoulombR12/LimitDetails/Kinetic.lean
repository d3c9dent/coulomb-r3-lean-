import CoulombR12.LimitDetails.Slope

/-! Time-uniform kinetic fluctuations. The loss from the time integral is bounded using T ≤ 1, and the constant is independent of n. -/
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

def amplitude (B : IntervalBackground) := |(1/2:ℝ)*B.C0^2|+|B.C0*B.Emax|

theorem kinetic (G : FlowData a T) (n : ℕ) [NeZero n] :
    let μ := samples G.extended (Fin n)
    eLpNorm (worst G.extended) 2 μ ≤
      eLpNorm (fun x => fluct G.extended x 0) 2 μ +
        (∫⁻ t in Icc 0 T, eLpNorm (slope G.extended t) 2 μ) ∧
    eLpNorm (fun x => fluct G.extended x 0) 2 μ +
        (∫⁻ t in Icc 0 T, eLpNorm (slope G.extended t) 2 μ) ≤
      ENNReal.ofReal (amplitude G.extended * (n:ℝ)^(-(1/2:ℝ))) := by
  intro μ
  refine ⟨minkowski G n,?_⟩
  have k := rate (zero_meas G n) (fluct_zero G n)
  have b (t) (ht : t ∈ Icc 0 T) :=
    rate (show Measurable (slope (n:=n) G.extended t) from (slope_m G n).of_uncurry_left)
      (slope_second G n ht)
  have ct : volume (Icc 0 T) ≤ 1 := by
    rw [Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr G.extended.hT_le_one
  have bound : (∫⁻ t in Icc 0 T, eLpNorm (slope G.extended t) 2 μ) ≤
      ENNReal.ofReal (|G.extended.C0*G.extended.Emax|/Real.sqrt n) := by
    refine (setLIntegral_mono measurable_const b).trans ?_
    rw [setLIntegral_const]
    exact mul_le_of_le_one_right' ct
  refine (add_le_add k bound).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_div,amplitude,Real.rpow_neg (Nat.cast_nonneg n),← Real.sqrt_eq_rpow,div_eq_mul_inv]

end
end CoulombR12.LimitDetails
