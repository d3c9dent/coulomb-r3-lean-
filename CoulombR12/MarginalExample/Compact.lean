import CoulombR12.MarginalExample.Atoms
import CoulombR12.AnchorMeasure.Center
import CoulombR3.Section4.SingularityThreshold

/-! A local L¹ bound on the singular pairing from its relative position coordinate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarginalExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
open PairTest (Pair gap ray shift test diff)
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}
    {f : Pair → ℝ}

def shear (q : Pair) := (q.1,q.2-q.1)

lemma loc (bp : 0 < b) :
    IntegrableOn (fun q : Pair => ‖coulombK q.2.1‖) (ball 0 b) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:R3) b)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0:PhasePoint) b)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have a : IntegrableOn (fun x : R3 => ‖coulombK x‖) (ball 0 b) := by
    simpa only [Real.rpow_one] using
      (CoulombR3.Section4.Singularity.kernel_power 1 bp).mpr (by norm_num)
  have e : IntegrableOn (fun x : PhasePoint => ‖coulombK x.1‖) (ball 0 b) := by
    rw [IntegrableOn,Measure.volume_eq_prod,
      show (0:PhasePoint) = (0,0) from rfl,←ball_prod_same,←Measure.prod_restrict]
    exact a.comp_fst _
  rw [IntegrableOn,Measure.volume_eq_prod,
    show (0:Pair) = (0,0) from rfl,←ball_prod_same,←Measure.prod_restrict]
  exact e.comp_snd _

def law (f : Pair → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- The pairing is integrable against every continuous compact density,
even without a product structure or an avoidance condition. -/
lemma integrable (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable H (law f) := by
  let K := tsupport f
  have k : IsCompact K := hs
  obtain ⟨B,bp,b⟩ := (k.image (show Continuous shear by unfold shear;fun_prop)).isBounded.exists_pos_norm_lt
  let q : Pair → ℝ := fun x => ‖coulombK x.2.1‖
  have e : Integrable ((ball 0 B).indicator q ∘ shear) :=
    AnchorMeasure.shear.integrable_comp_of_integrable
      ((loc bp).integrable_indicator measurableSet_ball)
  obtain ⟨C,w⟩ := k.exists_bound_of_continuousOn
    (f:=fun z => f z*‖z.1.2-z.2.2‖) (by fun_prop)
  rw [law,integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (e.const_mul |C|).mono'
    (hc.measurable.ennreal_ofReal.ennreal_toReal.smul H_m).aestronglyMeasurable ?_
  filter_upwards with z
  dsimp only [comp_apply]
  by_cases t : 0 ≤ f z
  · rw [ENNReal.toReal_ofReal t,norm_smul,Real.norm_of_nonneg t]
    by_cases h : f z = 0
    · rw [h,zero_mul]
      exact mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    have u : z ∈ K := subset_closure (show z ∈ Function.support f from h)
    have l : shear z ∈ ball 0 B := mem_ball_zero_iff.mpr (b _ ⟨z,u,rfl⟩)
    have a : q (shear z) = ‖coulombK (gap z)‖ := by
      change ‖coulombK (z.2.1-z.1.1)‖ = _
      rw [← neg_sub,coulombK_neg,norm_neg]
      rfl
    rw [indicator_of_mem l,a]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) (coulombK (gap z))
      (diff Prod.snd z)) t).trans ?_
    rw [mul_left_comm,mul_comm |C|]
    exact mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans (w z u)).trans (le_abs_self C)) (norm_nonneg _)
  rw [ENNReal.ofReal_of_nonpos (not_le.mp t).le,ENNReal.toReal_zero,zero_smul,norm_zero]
  exact mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => norm_nonneg _) _)

end
end CoulombR12.MarginalExample
