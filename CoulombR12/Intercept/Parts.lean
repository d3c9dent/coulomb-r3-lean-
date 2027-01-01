import CoulombR12.KeplerVolume.Projection
import CoulombR3.Section2.PulseWidth

/-! Integration by parts along a finite, signed Kepler arc. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Intercept
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}
open KeplerVolume (accel)
variable {p Q c T A : ℝ}

lemma derivative (K : KeplerSolution) (ht : t ∈ Ioo 0 K.T) :
    HasDerivAt K.v (accel K.N (K.z t)) t := by
  have m : Icc 0 K.T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have c : ContinuousOn (fun r => accel K.N (K.z r)) (Icc 0 K.T) :=
    K.coulombK_z_cont.const_smul (2/K.N)
  have hi := c.integrableOn_Icc (μ:=volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable m
  have d := intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht))).intervalIntegrable
    hm (c.continuousAt m)
  refine (d.add_const (K.v t)).congr_of_eventuallyEq ?_
  filter_upwards [m] with u hu
  exact sub_eq_iff_eq_add.mp (K.hv_int t (Ioo_subset_Icc_self ht) u hu)

lemma parts (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    K.z t - (t-s) • K.v t = K.z s -
      ∫ u in s..t, (u-s) • accel K.N (K.z u) := by
  have sub := uIcc_subset_Icc hs ht
  have c : ContinuousOn (fun r => accel K.N (K.z r)) (Icc 0 K.T) :=
    K.coulombK_z_cont.const_smul (2/K.N)
  have q := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u:=fun u : ℝ => u-s) (v:=K.v) (u':=fun _ => (1:ℝ))
    (v':=fun u => accel K.N (K.z u))
    (continuous_id.sub continuous_const).continuousOn (K.hv_cont.mono sub)
    (fun x _ => (hasDerivAt_id' x).sub_const s)
    (fun _ h => derivative K ⟨(le_min hs.1 ht.1).trans_lt h.1,h.2.trans_le (max_le hs.2 ht.2)⟩)
    intervalIntegrable_const (c.mono sub).intervalIntegrable
  simp only [one_smul,sub_self,zero_smul,sub_zero,←K.hz_int s hs t ht] at q
  rw [q]
  abel

end
end CoulombR12.Intercept
