import CoulombR12.PassageDetails.Rate

/-! The a.e. differential inequality, plus a pointwise version at every interior continuity point of the additional field. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PassageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open Passages
variable {P : IsolatedPair} {B : Bounds} {a b t s q x y p c d Q M L T : ℝ}
set_option synthInstance.maxSize 8192

def cost (P : IsolatedPair) (t : ℝ) :=
  (3+P.D₀)*P.energyH t + 2*(P.ε₀*P.Q)^2 + 2*(P.ε₀*P.Q)/(P.N*P.r t^2)

lemma identify (ht : t ∈ Ioo 0 P.s)
    (h : HasDerivAt (fun y => ∫ r in (0:ℝ)..y, rate P r) (rate P t) t) :
    HasDerivAt P.energyH (rate P t) t ∧ |deriv P.energyH t| ≤ cost P t := by
  have e : HasDerivAt P.energyH (rate P t) t := by
    refine (h.add_const (P.energyH 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with y m
    exact sub_eq_iff_eq_add.mp (P.energyH_sub m.1 (left_mem_Icc.mpr P.hs) m)
  exact ⟨e,e.deriv.symm ▸ P.energyH_integrand_bound (Ioo_subset_Icc_self ht)⟩

theorem differential (P : IsolatedPair) :
    ∀ᵐ t, t ∈ Ioo 0 P.s →
      HasDerivAt P.energyH (rate P t) t ∧ |deriv P.energyH t| ≤ cost P t := by
  filter_upwards [(rate_int P).ae_hasDerivAt_integral] with t h ht
  rw [uIcc_of_le P.hs] at h
  exact identify ht (h (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr P.hs))

theorem at_interior (ht : t ∈ Ioo 0 P.s) (h : ContinuousAt P.E t) :
    HasDerivAt P.energyH (rate P t) t ∧ |deriv P.energyH t| ≤ cost P t := by
  have m := Icc_mem_nhds ht.1 ht.2
  have c : ContinuousAt (rate P) t := by
    unfold rate
    exact ((((P.hu_cont.continuousAt m).inner (𝕜:=ℝ) h).sub
      (continuousAt_const.mul (((g_cont P).continuousAt m).inner (𝕜:=ℝ)
        (P.coulombK_y_cont.continuousAt m)))).add
      (continuousAt_const.mul ((P.hy_cont.continuousAt m).inner (𝕜:=ℝ)
        (P.hv_cont.continuousAt m))))
  have i := rate_int P
  have d := i.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr P.hs)
    (Ioo_subset_Icc_self ht) |>.trans Icc_subset_uIcc)
  have a := i.1
  exact identify ht (intervalIntegral.integral_hasDerivAt_right d
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem a.aestronglyMeasurable (Ioc_mem_nhds ht.1 ht.2)) c)

end
end CoulombR12.PassageDetails
