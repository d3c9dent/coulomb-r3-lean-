import CoulombR12.PathDetails.Scale
import CoulombR12.PathDetails.Decay

/-! Payment for each fixed length, allowing any fixed logarithmic power in the separated case. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open Initial (ud regularity)

theorem short_span (C : ℝ) (d : ℕ) (hd : d ≤ 300) :
    ∀ᶠ n : ℝ in atTop, C * (n * Fan.scale n ^ 2) ^ (d-1) *
      (Real.sqrt (Fan.scale n) + Real.log n ^ d * Fan.scale n * n ^ (1/3:ℝ)) ≤ n ^ (-(1/7:ℝ)) := by
  obtain ⟨u,v,_⟩ := room (d-1) (by omega)
  filter_upwards [log_gain 0 C u (by norm_num : (0:ℝ)<1/2),
    log_gain d C v (by norm_num : (0:ℝ)<1/2), eventually_gt_atTop (0:ℝ)] with n hl hr hn
  rw [scale_power hn,root hn]
  rw [Real.rpow_add hn,pow_zero] at hl
  rw [Real.rpow_add hn, Real.rpow_add hn] at hr
  change C * _ * (n^(fanExp/2) + Real.log n ^ d * n^fanExp * n ^ (1/3:ℝ)) ≤ _
  linarith only [hl,hr]

theorem separated (C : ℝ) (k j : ℕ) (hj : j ≤ 300) :
    ∀ᶠ n : ℝ in atTop, C * Real.log n ^ k * (n * Fan.scale n ^ 2) ^ (j-1) *
      (Real.sqrt (Fan.scale n) + n^(-2*ud) + n^(2*ud-regularity)) ≤ n ^ (-η/5) := by
  obtain ⟨_,_,l,m,r⟩ := room (j-1) (by omega)
  filter_upwards [log_gain k C l (by norm_num : (0:ℝ)<1/3),
    log_gain k C m (by norm_num : (0:ℝ)<1/3), log_gain k C r (by norm_num : (0:ℝ)<1/3),
    eventually_gt_atTop (0:ℝ)] with n hl hm hr hn
  rw [scale_power hn,root hn]
  rw [Real.rpow_add hn] at hl hm hr
  linarith only [hl,hm,hr]

end
end CoulombR12.PathDetails
