import CoulombR12.LimitDetails.Norm

/-! Identify the time derivative at interior dates, then bound the L² supremum by the initial norm plus the integral of the centred power norms. -/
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

theorem derivative (G : FlowData a T) (x : State n) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fluct G.extended x) (slope G.extended t x) t := by
  have m : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hi := (slope_cont G x).integrableOn_Icc (μ:=volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    hi.aestronglyMeasurable m
  have d := intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc G.origin (Ioo_subset_Icc_self ht))).intervalIntegrable
    hm ((slope_cont G x).continuousAt m)
  apply (d.add_const (fluct G.extended x 0)).congr_of_eventuallyEq
  filter_upwards [m] with u hu
  rw [intervalIntegral.integral_of_le hu.1,←integral_Icc_eq_integral_Ioc]
  exact sub_eq_iff_eq_add.mp (fluct_path G x hu)

lemma zero_meas (G : FlowData a T) (n : ℕ) :
    Measurable (fun x : State n => fluct G.extended x 0) := by
  have c (i : Fin n) : Continuous (fun x : State n => refKin G.extended 0 (x i)) := by
    simp only [ref_zero,ke]
    fun_prop
  exact (((continuous_finsetSum _ fun i _ => c i).div_const _).sub continuous_const).measurable

theorem minkowski (G : FlowData a T) (n : ℕ) :
    let μ := samples G.extended (Fin n)
    eLpNorm (worst G.extended) 2 μ ≤
      eLpNorm (fun x => fluct G.extended x 0) 2 μ +
        ∫⁻ t in Icc 0 T, eLpNorm (slope G.extended t) 2 μ := by
  intro μ
  let g := fun x : State n => ∫ t in Icc 0 T, |slope G.extended t x|
  have k : eLpNorm (worst G.extended) 2 μ ≤
      eLpNorm ((fun x => ‖fluct G.extended x 0‖) + g) 2 μ := by
    refine eLpNorm_mono_real (worst_m G n).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (worst_nn G x),Pi.add_apply,Real.norm_eq_abs]
    exact worst_le G x
  refine (k.trans (eLpNorm_add_le (by norm_num))).trans ?_
  rw [eLpNorm_norm _ (zero_meas G n).aestronglyMeasurable]
  exact add_le_add le_rfl (time (slope G.extended) (slope_m G n)
    (fun x => (slope_cont G x).abs.integrableOn_Icc))

end
end CoulombR12.LimitDetails
