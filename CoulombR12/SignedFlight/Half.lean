import CoulombR12.SignedFlight.Charge

/-! A half of the relative Kepler impulse corrects each individual velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SignedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move

def reverse (K : KeplerSolution) : KeplerSolution where
  T := K.T
  hT := K.hT
  N := K.N
  hN := K.hN
  z := fun u => -K.z u
  v := fun u => -K.v u
  hz_cont := K.hz_cont.neg
  hv_cont := K.hv_cont.neg
  hz_pos := by intro u hu;rw [norm_neg];exact K.hz_pos u hu
  hz_int := by
    intro x hx y hy
    rw [intervalIntegral.integral_neg,←K.hz_int x hx y hy]
    abel
  hv_int := by
    intro x hx y hy
    simp only [coulombK_neg,smul_neg,intervalIntegral.integral_neg,←K.hv_int x hx y hy]
    abel

def impulseError (P : GroupSystem n) (i j : Fin n) (K : KeplerSolution) (t : ℝ) :=
  (2/P.N) • (coulombK (P.x i t-P.x j t) - coulombK (K.z t))

lemma half (ph : Actual B P) (hs : s ∈ Icc 0 P.t₁) (hb : b ∈ Icc 0 P.t₁)
    (us : s ∈ Icc 0 K.T) (ub : b ∈ Icc 0 K.T) (eq : K.N = P.N)
    (bound : ∫ t in min s b..max s b, ‖impulseError P i j K t‖ ≤ 2*D) :
    ‖(∫ t in s..b, bulkPairForce P i j t) - (1/2:ℝ) • (K.v b-K.v s)‖ ≤ D := by
  have v : ‖∫ t in s..b, impulseError P i j K t‖ ≤ 2*D := by
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    rwa [intervalIntegral.integral_of_le (min_le_max ..)] at bound
  have d (t : ℝ) : impulseError P i j K t = (2:ℝ) • bulkPairForce P i j t -
      (2/K.N) • coulombK (K.z t) := by
    rw [impulseError,bulkPairForce,smul_sub,smul_smul,eq,div_eq_mul_inv]
  have j₁ : IntervalIntegrable (fun t => (2:ℝ) • bulkPairForce P i j t) volume s b := (((pair_cont ph i j).const_smul (2:ℝ)).mono (uIcc_subset_Icc hs hb)).intervalIntegrable
    (μ:=volume)
  have j₂ : IntervalIntegrable (fun t => (2/K.N) • coulombK (K.z t)) volume s b := ((K.coulombK_z_cont.const_smul (2/K.N)).mono (uIcc_subset_Icc us ub)).intervalIntegrable
    (μ:=volume)
  simp_rw [d] at v
  rw [intervalIntegral.integral_sub j₁ j₂,intervalIntegral.integral_smul,←K.hv_int s us b ub] at v
  have g := norm_smul (2:ℝ) ((∫ t in s..b, bulkPairForce P i j t) - (1/2:ℝ) • (K.v b-K.v s))
  rw [smul_sub,smul_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at g
  linarith only [v,g]

end
end CoulombR12.SignedFlight
