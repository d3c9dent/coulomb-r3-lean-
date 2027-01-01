import CoulombR12.ClampedFlight.Slices

/-! Fubini bounds the whole velocity correction by the first moment about launch, in both time directions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

def tail (b : ℝ) (force : ℝ → R3) (t : ℝ) := ∫ s in t..b, force s

theorem tail_cont (e : IntegrableOn force (uIcc a b)) :
    ContinuousOn (tail b force) (uIcc a b) := by
  have c : ContinuousOn (fun _ : ℝ => ∫ t in a..b, force t) (uIcc a b) := continuousOn_const
  refine (c.sub (intervalIntegral.continuousOn_primitive_interval e)).congr ?_
  intro s hs
  exact (intervalIntegral.integral_interval_sub_left e.intervalIntegrable
    (e.mono_set (uIcc_subset_uIcc left_mem_uIcc hs)).intervalIntegrable).symm

theorem tail_charge (e : IntegrableOn force (uIcc a b)) :
    (∫ t in uIcc a b, ‖tail b force t‖) ≤
      ∫ s in uIcc a b, |s-a| * ‖force s‖ := by
  have i := costI e
  have l := (tail_cont e).norm.integrableOn_compact (μ:=volume) isCompact_uIcc
  refine (integral_mono_ae l i.integral_prod_left ?_).trans_eq ?_
  · exact (ae_restrict_mem measurableSet_uIcc).mono fun t ht => row_le ht
  refine (integral_integral_swap i).trans ?_
  exact setIntegral_congr_fun measurableSet_uIcc fun s hs => column_eq hs

end
end CoulombR12.ClampedFlight
