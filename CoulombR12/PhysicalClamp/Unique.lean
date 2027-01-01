import CoulombR12.RetainedForce.Fixed
import CoulombR12.ClampedField.Integral

/-! A two-sided uniqueness test on any closed interval for position, velocity and acceleration differences. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

lemma unique {X V A : ℝ → R3} (lp : 0 ≤ L)
    (hs : s ∈ Icc a b) (hx : ContinuousOn X (Icc a b))
    (hv : ContinuousOn V (Icc a b)) (ha : ContinuousOn A (Icc a b))
    (step : ∀ t ∈ Icc a b, X t = ∫ r in s..t, V r)
    (accel : ∀ t ∈ Icc a b, V t = ∫ r in s..t, A r)
    (bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ L*‖X t‖) :
    ∀ t ∈ Icc a b, X t = 0 ∧ V t = 0 := by
  let d := fun t => ‖X t‖+‖V t‖
  have h : ContinuousOn d (Icc a b) := hx.norm.add hv.norm
  have k : 0 ≤ 1+L := by positivity
  have f (t) (ht : t ∈ Icc a b) :
      d t ≤ 0 + ∫ r in uIoc s t, (1+L)*d r := by
    have m := uIcc_subset_Icc hs ht
    have i := (hv.mono m).intervalIntegrable (μ:=volume)
    have j := (ha.mono m).intervalIntegrable (μ:=volume)
    have r := ((continuousOn_const (c:=1+L)).mul h).mono m
    have l := r.intervalIntegrable (μ:=volume)
    dsimp only [d]
    rw [zero_add,step t ht,accel t ht]
    refine (add_le_add intervalIntegral.norm_integral_le_integral_norm_uIoc
      intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    rw [←integral_add i.norm.def' j.norm.def']
    refine setIntegral_mono_on (i.norm.def'.add j.norm.def') l.def' measurableSet_uIoc ?_
    intro u hu
    change ‖V u‖ + ‖A u‖ ≤ (1+L)*(‖X u‖+‖V u‖)
    linarith only [bound u (m (uIoc_subset_uIcc hu)),norm_nonneg (X u),
      mul_nonneg lp (norm_nonneg (V u))]
  intro t ht
  have y := rough_gronwall_unordered hs k (le_refl (0:ℝ)) h f t ht
  rw [zero_mul] at y
  dsimp only [d] at y
  exact ⟨norm_le_zero_iff.mp (by linarith [norm_nonneg (V t)]),
    norm_le_zero_iff.mp (by linarith [norm_nonneg (X t)])⟩

end
end CoulombR12.PhysicalClamp
