import CoulombR12.Mixed.Classes
import CoulombR3.Section2.RoughIntegralFlow

/-! Volterra comparison of positions. The acceleration of the retained
pair is integrated with its distance to the observation time. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}

def weighted (f : ℝ → ℝ) (s : ℝ) := ∫ t in Icc 0 s, (s-t)*f t

theorem weighted_nonneg {f : ℝ → ℝ} (h : ∀ t ∈ Icc 0 s, 0 ≤ f t) :
    0 ≤ weighted f s :=
  setIntegral_nonneg measurableSet_Icc fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (h t ht)

theorem weighted_mono {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 s))
    (h : ∀ t ∈ Icc 0 s, 0 ≤ f t) (l : u ≤ s) :
    weighted f u ≤ weighted f s := by
  have i : Icc 0 u ⊆ Icc 0 s := Icc_subset_Icc_right l
  have y := ((continuousOn_const (c:=s)).sub continuousOn_id).mul c
  have z := ((continuousOn_const (c:=u)).sub continuousOn_id).mul c
  refine (setIntegral_mono_on ((z.integrableOn_Icc).mono_set i)
    ((y.integrableOn_Icc).mono_set i) measurableSet_Icc
      (fun t ht => mul_le_mul_of_nonneg_right (sub_le_sub_right l _) (h t (i ht)))).trans ?_
  exact setIntegral_mono_set y.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht =>
      mul_nonneg (sub_nonneg.mpr ht.2) (h t ht))) i.eventuallySubset

theorem twice {f : ℝ → ℝ} (hs : 0 ≤ s) (c : ContinuousOn f (Icc 0 s)) :
    (∫ u in (0:ℝ)..s, (∫ t in (0:ℝ)..u, f t)) = weighted f s := by
  rw [double_integral_eq_weighted_forward hs c.integrableOn_Icc,
    intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc]
  rfl

theorem twice_bound {f : ℝ → ℝ} (hs : 0 ≤ s) (l : s ≤ 1)
    (c : ContinuousOn f (Icc 0 s)) (h : ∀ t ∈ Icc 0 s, 0 ≤ f t) :
    weighted f s ≤ ∫ t in uIoc 0 s, f t := by
  rw [uIoc_of_le hs,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_on (((continuousOn_const.sub continuousOn_id).mul c).integrableOn_Icc)
    c.integrableOn_Icc measurableSet_Icc (fun t ht =>
      mul_le_of_le_one_left (h t ht) (by change s-t ≤ 1; linarith [ht.1]))

theorem primitive {f : ℝ → ℝ} (hs : 0 ≤ s) (c : ContinuousOn f (Icc 0 s)) :
    IntervalIntegrable (fun u => ∫ t in (0:ℝ)..u, f t) volume 0 s :=
  (intervalIntegral.continuousOn_primitive_interval'
    (c.intervalIntegrable_of_Icc hs) left_mem_uIcc).intervalIntegrable

theorem position {f x : ℝ → ℝ} {v : ℝ → R3}
    (hs : 0 ≤ s) (l : s ≤ 1) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (c : ContinuousOn f (Icc 0 s)) (h : ∀ t ∈ Icc 0 s, 0 ≤ f t)
    (cx : ContinuousOn x (Icc 0 s)) (cv : IntervalIntegrable v volume 0 s)
    (step : ∀ t ∈ Icc 0 s, x t = ‖∫ u in (0:ℝ)..t, v u‖)
    (bound : ∀ t ∈ Icc 0 s, ‖v t‖ ≤ A + (∫ u in (0:ℝ)..t, f u) +
      (∫ u in (0:ℝ)..t, K*x u)) : x s ≤ (A+weighted f s)*Real.exp K := by
  have wn := weighted_nonneg h
  have nn (t : ℝ) (u : t ∈ Icc 0 s) : 0 ≤ K*x t :=
    mul_nonneg hk (by rw [step t u]; positivity)
  refine le_trans (b := (A+weighted f s)*Real.exp (K*|s-0|)) ?_
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right hk
      (by rw [sub_zero,abs_of_nonneg hs]; exact l))) (by positivity))
  refine rough_gronwall_unordered (left_mem_Icc.mpr hs) hk (by positivity) cx ?_
    s (right_mem_Icc.mpr hs)
  intro t ht
  have i : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have j : uIcc 0 t ⊆ uIcc 0 s := by rw [uIcc_of_le hs,uIcc_of_le ht.1]; exact i
  have a := primitive ht.1 (c.mono i)
  have g : ContinuousOn (fun u => K*x u) (Icc 0 t) := continuousOn_const.mul (cx.mono i)
  have b := primitive ht.1 g
  rw [step t ht]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    ((intervalIntegral.integral_mono_on ht.1 (cv.mono_set j).norm
      ((intervalIntegrable_const.add a).add b) (fun u hu => bound u (i hu))).trans ?_)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add a) b,
    intervalIntegral.integral_add intervalIntegrable_const a,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,twice ht.1 (c.mono i),twice ht.1 g]
  exact add_le_add (add_le_add (mul_le_of_le_one_left ha (ht.2.trans l))
    (weighted_mono c h ht.2)) (twice_bound ht.1 (ht.2.trans l) g (fun _ m => nn _ (i m)))

end Passages.Marks
end
end CoulombR12
