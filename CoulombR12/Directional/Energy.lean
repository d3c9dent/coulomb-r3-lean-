import CoulombR12.Directional.Trial

/-! Coercivity for short intervals and a uniform lower bound on all Rayleigh quotients. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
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

variable {u v₀ v₁ : ℝ → R3}
attribute [local irreducible] m

/-- Cauchy--Schwarz in a form with no square roots or reciprocal lengths. -/
theorem mean_bound (h : Square u 0 t) (ht : 0 ≤ t) :
    ‖path u t‖^2 ≤ t * kinetic u t := by
  rcases ht.eq_or_lt with e|e
  · subst t; simp
  let q := ‖path u t‖
  have i := intervalIntegral.norm_integral_le_integral_norm (f:=u) (μ:=volume) ht
  have m : ∫ x in (0:ℝ)..t, (2*q*t)*‖u x‖ ≤
      ∫ x in (0:ℝ)..t, (t^2*‖u x‖^2+q^2) := by
    apply intervalIntegral.integral_mono_on ht (h.int.norm.const_mul _)
      ((h.sq.const_mul _).add intervalIntegrable_const)
    intro x _
    nlinarith only [sq_nonneg (t*‖u x‖-q)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h.sq.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at m
  have g := mul_le_mul_of_nonneg_left i (show 0 ≤ 2*q*t by unfold q; positivity)
  change q^2 ≤ t * (∫ x in (0:ℝ)..t, ‖u x‖^2)
  change 2*q*t*q ≤ _ at g
  apply le_of_mul_le_mul_left _ e
  linarith only [g,m]

theorem energy_bound (h : Square u 0 S) (ht : t ∈ Icc 0 S) :
    ‖path u t‖^2 ≤ S*kinetic u S := by
  have k : kinetic u t ≤ kinetic u S :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => sq_nonneg _) h.sq
  exact (mean_bound (h.restrict le_rfl ht.1 ht.2) ht.1).trans
    (mul_le_mul ht.2 k (kinetic_nn _ ht.1) (ht.1.trans ht.2))

theorem action_bound (h : Square u 0 S) (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    |action P u S - kinetic u S| ≤ P.M*S^2*kinetic u S := by
  rw [action_eq h P hs i,add_sub_cancel_left,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=P.M*(S*kinetic u S)) (fun t ht => ?_)).trans_eq
  · rw [sub_zero,abs_of_nonneg hs]
    ring
  have a : t ∈ Icc 0 S := uIcc_of_le hs ▸ uIoc_subset_uIcc ht
  rw [Real.norm_eq_abs]
  exact (bound P (Icc_subset_Icc_right i a) _).trans
    (mul_le_mul_of_nonneg_left (energy_bound h a) P.m_nonneg)

theorem action_lower (h : Square u 0 S) (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    (1-P.M*S^2)*kinetic u S ≤ action P u S := by
  linarith [(abs_le.mp (action_bound h P hs i)).1]

end
end CoulombR12.Directional
