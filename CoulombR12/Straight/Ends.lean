import CoulombR12.Straight.Radius

/-! Both infinite endpoints of the primitive. No finite time truncation in the integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Straight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval ContDiff
variable {n : ℕ} {t u b r d w N : ℝ} {p v : R3}

lemma endpoint (b : ℝ) (wp : 0 < w) :
    Tendsto (primitive b w) atTop (𝓝 (1/w/b^2)) := by
  have s : Tendsto (fun t : ℝ => Real.sqrt ((b/t)^2+w^2)) atTop (𝓝 w) := by
    have k : Tendsto (fun t : ℝ => (b/t)^2+w^2) atTop (𝓝 ((0:ℝ)^2+w^2)) :=
      (((tendsto_const_nhds (x:=b)).div_atTop (tendsto_id (α:=ℝ))).pow 2).add_const (w^2)
    have g := k.sqrt
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq wp.le] at g
    exact g
  refine ((tendsto_const_nhds (x:=(1:ℝ))).div s wp.ne' |>.div_const (b^2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e : (b/t)^2+w^2 = (b^2+(w*t)^2)/t^2 := by field_simp
  dsimp only [Pi.div_apply,primitive,radius]
  rw [e,Real.sqrt_div (by positivity),Real.sqrt_sq ht.le,one_div,inv_div]

lemma other_endpoint (b : ℝ) (wp : 0 < w) :
    Tendsto (primitive b w) atBot (𝓝 (-(1/w/b^2))) := by
  refine (((endpoint b wp).comp tendsto_neg_atBot_atTop).neg).congr ?_
  intro t
  simp [primitive,even,neg_div]

theorem coefficient (bp : 0 < b) (wp : 0 < w) :
    (∫ t, coeff b w t) = 2/(w*b^2) := by
  rw [integral_of_hasDerivAt_of_tendsto (derivative bp w)
    (integrable bp wp) (other_endpoint b wp) (endpoint b wp)]
  ring

end
end CoulombR12.Straight
