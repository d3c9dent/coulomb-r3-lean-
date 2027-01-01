import CoulombR12.Dates.Intense
import CoulombR12.LaunchDetails.Log

/-! The low-height deletion uses the actual minimum radius. Keep both factors in the dyadic scale and isolate the logarithmic losses in the two directions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OmissionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles
open Filter Asymptotics
variable {n : ℕ} {N p Q w L U C x y τ ψ b δ G G₀ d lam ε r M μ a : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {A : Graph.Settings}
    {B : VlasovBackground} {cal : Calibration B}

def radius (N y τ : ℝ) := N^(-(1/2:ℝ)) * N^(y/2+τ)

theorem exponent (np : 0 < N) (y τ : ℝ) :
    radius N y τ = N^(-(1/2:ℝ)+y/2+τ) := by
  unfold radius
  rw [←Real.rpow_add np,add_assoc]

theorem squared (np : 0 < N) (y τ : ℝ) :
    radius N y τ ^ 2 = N^(-1+y+2*τ) := by
  rw [exponent np,←Real.rpow_mul_natCast np.le]
  congr 1
  push_cast
  ring

theorem price_identity (np : 0 < N) (pp : 0 < p) (qp : 0 < Q) (y τ : ℝ) :
    (radius N y τ / p)^2 = (N^τ*Q)^2 * (N^y * pulseAmp N p Q) := by
  rw [div_pow,squared np,show (-1+y+2*τ) = -1+y+τ*↑(2:ℕ) by norm_num;ring,
    Real.rpow_add np,Real.rpow_add np,Real.rpow_mul_natCast np.le,Real.rpow_neg np.le,
    Real.rpow_one,pulseAmp]
  field_simp

theorem quotient (np : 0 < N) (pp : 0 < p) (qp : 0 < Q) (lp : 0 < L)
    (dy : N^y ≤ w) (lower : pulseAmp N p Q ≤ L*w) (τ : ℝ) :
    radius N y τ / p ≤ Real.sqrt L * (N^τ * Q * w) := by
  have wp := (Real.rpow_pos_of_pos np _).trans_le dy
  apply le_of_sq_le_sq _ (by positivity)
  rw [price_identity np pp qp,mul_pow (Real.sqrt L),Real.sq_sqrt lp.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul dy lower
    (by unfold pulseAmp;positivity) wp.le) (sq_nonneg (N^τ*Q))).trans_eq (by ring)

theorem low (np : 0 < N) (pp : 0 < p) (qp : 0 < Q) (up : 0 ≤ U)
    (upper : w ≤ U*pulseAmp N p Q) (peak : (N*p^2*Q)⁻¹ ≤ N^(-ψ/100)) (τ : ℝ) :
    N^τ * Q * w ≤ U*N^(τ-ψ/100) := by
  have d : Q*pulseAmp N p Q = (N*p^2*Q)⁻¹ := by
    unfold pulseAmp;field_simp
  rw [mul_assoc,sub_eq_add_neg,←neg_div,Real.rpow_add np,mul_left_comm U]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left upper qp.le).trans ?_)
    (Real.rpow_nonneg np.le _)
  rw [mul_left_comm Q,d]
  exact mul_le_mul_of_nonneg_left peak up

end
end CoulombR12.OmissionDetails
