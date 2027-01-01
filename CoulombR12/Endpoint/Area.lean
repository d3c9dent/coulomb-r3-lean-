import CoulombR12.Endpoint.Chart
import CoulombR12.Secants.Returns

/-! The two endpoint strips have quadratic area in their width. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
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
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

open Returns
variable {B : ℝ} {o : Observation}

def gap (T : ℝ) (o : Observation) := T - |o.2-o.1.1|

def strip (T l r : ℝ) : Set Observation :=
  {o | l ≤ gap T o ∧ gap T o ≤ r}

theorem measurable (T l r : ℝ) : MeasurableSet (strip T l r) := by
  have h : Continuous (gap T) := by unfold gap;fun_prop
  exact h.measurable measurableSet_Icc

lemma rectangle (R : ℝ) (hr : 0 ≤ r) (a b : ℝ) :
    (observations T R).real ((Icc a (a+r) ×ˢ univ) ×ˢ Icc b (b+r)) ≤
      r^2*(velocities R).real univ := by
  have k (x : ℝ) : (times T).real (Icc x (x+r)) ≤ r := by
    rw [times,measureReal_restrict_apply measurableSet_Icc]
    apply (measureReal_mono inter_subset_left (isCompact_Icc.measure_lt_top.ne)).trans
    rw [Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hr]
  rw [observations,launches,measureReal_prod_prod,measureReal_prod_prod]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (k a) measureReal_nonneg)
    (k b) measureReal_nonneg (mul_nonneg hr measureReal_nonneg)).trans_eq (by ring)

/-- Area of either corner strip, with both time orders retained. -/
theorem area (T R d l : ℝ) (hr : 0 ≤ r) :
    (away T R d).real (strip T l r) ≤ 2*r^2*(velocities R).real univ := by
  let box (a b : ℝ) : Set Observation := (Icc a (a+r) ×ˢ univ) ×ˢ Icc b (b+r)
  have m : strip T l r ≤ᵐ[away T R d] box 0 (T-r) ∪ box (T-r) 0 := by
    filter_upwards [ae_away T R d] with y hy h
    obtain ⟨⟨i,j⟩,⟨k,n⟩,_⟩ := hy
    have q : T - |y.2-y.1.1| ≤ r := h.2
    rcases le_total y.1.1 y.2 with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at q
      exact Or.inl ⟨⟨⟨i,by linarith⟩,trivial⟩,by linarith,by linarith⟩
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at q
    exact Or.inr ⟨⟨⟨by linarith,by linarith⟩,trivial⟩,k,by linarith⟩
  apply (show (away T R d).real (strip T l r) ≤
      (observations T R).real (box 0 (T-r) ∪ box (T-r) 0) from
    ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono_ae m).trans
      (Measure.restrict_le_self (s:=lag d) (μ:=observations T R) _))).trans
  exact (measureReal_union_le ..).trans ((add_le_add (rectangle (T:=T) R hr 0 (T-r))
    (rectangle (T:=T) R hr (T-r) 0)).trans_eq (by ring))

end
end CoulombR12.Endpoint
