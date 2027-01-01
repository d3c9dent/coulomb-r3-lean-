import CoulombR12.Dependence.Field

/-! Gronwall estimate with constants determined by the reference density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

structure Prefix (P : Density T) (Q : Density S) (θ : ℝ → ℝ) (t : ℝ) : Prop where
  le : S ≤ T
  time : t ∈ Icc 0 S
  small : ∀ s ∈ Icc 0 t, θ s ≤ 1
  close : ∀ s ∈ Icc 0 t, Close P Q s (θ s)

def growth (P : Density T) := Real.exp (ceiling P*T)
lemma growth_pos (P : Density T) : 0 < growth P := Real.exp_pos _
lemma growth_one (P : Density T) (tn : 0 ≤ T) : 1 ≤ growth P :=
  Real.one_le_exp (mul_nonneg (pos P).le tn)

namespace Prefix
lemma sub (q : Prefix P Q θ t) : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right q.time.2
lemma inside (q : Prefix P Q θ t) : Icc 0 t ⊆ Icc 0 T :=
  Icc_subset_Icc_right (q.time.2.trans q.le)

theorem lip (q : Prefix P Q θ t) (hs : s ∈ Icc 0 t) (z w : PhasePoint) :
    ‖Q.move t s z - Q.move t s w‖ ≤ growth P * ‖z-w‖ := by
  let f (r : ℝ) := ‖Q.move t r z - Q.move t r w‖
  have c : ContinuousOn f (Icc 0 t) := ((Q.curve_cont t z).sub (Q.curve_cont t w)).norm.continuousOn
  have d : |s-t| ≤ T := by
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith only [hs.1,q.time.2,q.le]
  have j := right_mem_Icc.mpr q.time.1
  rw [mul_comm]
  refine le_trans (b:=‖z-w‖ * Real.exp (ceiling P*|s-t|)) ?_
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left d (pos P).le)) (norm_nonneg _))
  refine rough_gronwall_unordered j (pos P).le (norm_nonneg _) c ?_ s hs
  intro r hr
  have k := uIcc_subset_Icc j hr
  have l := uIoc_subset_uIcc.trans k
  have i := ((Q.rhs_cont t z).mono (k.trans q.sub)).intervalIntegrable (μ:=volume)
  have m := ((Q.rhs_cont t w).mono (k.trans q.sub)).intervalIntegrable (μ:=volume)
  have a : IntegrableOn (fun u => ceiling P * f u) (uIoc t r) :=
    ((continuousOn_const.mul c).integrableOn_Icc).mono_set l
  unfold f
  rw [Q.move_ode q.time (q.sub hr) z,Q.move_ode q.time (q.sub hr) w,
    add_sub_add_comm,← intervalIntegral.integral_sub i m]
  refine (norm_add_le ..).trans (add_le_add le_rfl
    (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_on (i.sub m).norm.def' a measurableSet_uIoc ?_)))
  intro u hu
  have p := l hu
  exact (q.close u p).vector (q.sub p) (q.inside p) (q.small u p) (Q.move t u z) (Q.move t u w)

end Prefix

end
end CoulombR12.Dependence
