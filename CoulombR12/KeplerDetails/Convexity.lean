import CoulombR12.KeplerDetails.Motion

/-! The displayed radial acceleration is the second derivative, with the positive centrifugal term kept separate from the inverse-square term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {K : KeplerSolution} {N C Q H T a b t u p c m L : ℝ}
set_option synthInstance.maxSize 8192

def accel (K : KeplerSolution) (t : ℝ) :=
  (‖K.v t‖^2 * ‖K.z t‖^2 - (inner ℝ (K.z t) (K.v t))^2) / ‖K.z t‖^3 +
  inner ℝ (K.z t) (force K t) / ‖K.z t‖

theorem second (ht : t ∈ Ioo 0 K.T) : HasDerivAt (speed K) (accel K t) t := by
  have rp := K.hz_pos t (Ioo_subset_Icc_self ht)
  obtain ⟨dx,dv⟩ := equations ht
  refine ((dx.inner ℝ dv).div (radius ht) rp.ne').congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  unfold speed accel
  field_simp
  ring

theorem convex (ht : t ∈ Icc 0 K.T) :
    2 * (K.N * ‖K.z t‖^2)⁻¹ ≤ accel K t := by
  have rp := K.hz_pos t ht
  have np := K.hN
  have g := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (K.z t) (K.v t)) 2
  rw [sq_abs,mul_pow,mul_comm] at g
  have e : inner ℝ (K.z t) (force K t) / ‖K.z t‖ = 2 * (K.N * ‖K.z t‖^2)⁻¹ := by
    rw [force,real_inner_smul_right,inner_coulombK_self]
    field_simp
  unfold accel
  rw [e]
  exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr g) (by positivity))

theorem second_derivative (ht : t ∈ Ioo 0 K.T) :
    deriv (deriv (fun s => ‖K.z s‖)) t = accel K t ∧ 2/(K.N*‖K.z t‖^2) ≤ accel K t := by
  have e : HasDerivAt (deriv (fun s => ‖K.z s‖)) (accel K t) t := by
    refine (second ht).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (radius hs).deriv
  exact ⟨e.deriv, by rw [div_eq_mul_inv]; exact convex (Ioo_subset_Icc_self ht)⟩

end
end CoulombR12.KeplerDetails
