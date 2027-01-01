import CoulombR12.Variation.Line

/-! Integration by parts for the corrected path with a uniform quadratic error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

namespace Flight
variable (F : Flight P f u j a b)
include F

lemma corrected (v w : R3) :
    Arc (fun t => f t + line a v w t) (fun t => u t + w) a b :=
  Arc.smooth F.lt.le (F.cf.add (line_cont _ _ _).continuousOn) (F.cu.add continuousOn_const)
    (fun t h => (F.ft h).add (line_deriv _ _ _ t))

theorem parts (v w : R3)
    (h : ∀ t ∈ Icc a b, ‖w‖^2+P.M*‖line a v w t‖^2 ≤ C) :
    score P 0 (fun t => f t + line a v w t) (fun t => u t + w) a b ≤
      ⟪f b + (2:ℝ) • line a v w b,u b⟫ - ⟪(2:ℝ) • v,u a⟫ + (b-a)*C := by
  let Y (t : ℝ) := f t + (2:ℝ) • line a v w t
  let H (t : ℝ) := ⟪Y t,u t⟫ + t*C
  let D (t : ℝ) := ⟪Y t,j t⟫ + ⟪u t + (2:ℝ) • w,u t⟫ + C
  have yc : ContinuousOn Y (Icc a b) :=
    F.cf.add ((line_cont _ _ _).const_smul (2:ℝ)).continuousOn
  have hc : ContinuousOn H (Icc a b) := (yc.inner F.cu).add (continuous_id.mul
    continuous_const).continuousOn
  have dc : ContinuousOn D (Icc a b) :=
    ((yc.inner F.cj).add ((F.cu.add continuousOn_const).inner F.cu)).add continuousOn_const
  have d (t) (ht : t ∈ Ioo a b) : HasDerivAt H (D t) t := by
    have e : HasDerivAt Y (u t + (2:ℝ) • w) t :=
      (F.ft ht).add ((line_deriv a v w t).const_smul (2:ℝ))
    simpa only [one_mul] using! (e.inner ℝ (F.ut ht)).add ((hasDerivAt_id' t).mul_const C)
  apply (intervalIntegral.integral_mono_on F.lt.le
    ((F.corrected v w).int P 0 F.ha F.hb) (dc.intervalIntegrable_of_Icc F.lt.le) ?_).trans_eq
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le F.lt.le hc d
      (dc.intervalIntegrable_of_Icc F.lt.le)]
    simp only [H,Y,F.start,zero_add,at_left]
    ring
  intro t ht
  simp only [D,Y,integrand,sub_zero,one_mul,norm_add_sq_real,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm w (u t)]
  have q := F.adverse t ht (line a v w t)
  rw [inner_add_left,real_inner_smul_left] at q
  linarith only [q,h t ht]

end Flight

end
end CoulombR12.Variation
