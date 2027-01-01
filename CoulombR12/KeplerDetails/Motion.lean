import CoulombR3.Section2.PulseMain

/-! Recover the pointwise Kepler equation from the actual integral solution and keep the explicit radius and velocity bounds at every time. -/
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

lemma differentiates {x f : ℝ → R3}
    (h : ContinuousOn f (Icc 0 T))
    (e : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, x t - x s = ∫ u in s..t, f u)
    (ht : t ∈ Ioo 0 T) : HasDerivAt x (f t) t := by
  have a := Icc_mem_nhds ht.1 ht.2
  have b := Ioo_subset_Icc_self ht
  have u := h.integrableOn_Icc (μ:=volume)
  have g := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem u.aestronglyMeasurable a
  have d := intervalIntegral.integral_hasDerivAt_right
    (u.mono_set (uIcc_subset_Icc b b)).intervalIntegrable g (h.continuousAt a)
  refine (d.add_const (x t)).congr_of_eventuallyEq ?_
  filter_upwards [a] with y hy
  exact sub_eq_iff_eq_add.mp (e t b y hy)

def force (K : KeplerSolution) (t : ℝ) := (2 / K.N) • coulombK (K.z t)
def speed (K : KeplerSolution) (t : ℝ) := inner ℝ (K.z t) (K.v t) / ‖K.z t‖

theorem equations (ht : t ∈ Ioo 0 K.T) :
    HasDerivAt K.z (K.v t) t ∧ HasDerivAt K.v (force K t) t :=
  ⟨differentiates K.hv_cont K.hz_int ht,
    differentiates (f:=force K) ((continuousOn_const (c:=(2:ℝ)/K.N)).smul K.coulombK_z_cont) K.hv_int ht⟩

theorem radius (ht : t ∈ Ioo 0 K.T) :
    HasDerivAt (fun u => ‖K.z u‖) (speed K t) t := by
  have rp := K.hz_pos t (Ioo_subset_Icc_self ht)
  have h := (equations ht).1.norm_sq.sqrt (pow_ne_zero 2 rp.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  exact h.congr_deriv (by unfold speed; field_simp)

theorem separation (ha : a ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    0 < 2/(K.N*K.energy a) ∧ 2/(K.N*K.energy a) ≤ ‖K.z t‖ ∧
    ‖K.v t‖ ≤ Real.sqrt (2*K.energy a) := by
  have np := K.hN
  have rp := K.hz_pos t ht
  have e := K.energy_const ha ht
  have h : 2/(K.N*‖K.z t‖) ≤ K.energy a := by
    rw [←e, KeplerSolution.energy]
    exact le_add_of_nonneg_left (by positivity)
  have ep := lt_of_lt_of_le (by positivity) h
  refine ⟨by positivity,?_,K.norm_v_le_sqrt_energy ha ht⟩
  rw [div_le_iff₀ (by positivity)]
  exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (by ring)

end
end CoulombR12.KeplerDetails
