import CoulombR12.Centres.Profile

/-! An impulse estimate in each common cell, centered at the minimum of the faster of the two copies. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Repetition
variable {V E : Type} {J : ℕ} {s N C L : ℝ}
open Passages Angles
variable {B : VlasovBackground} {D : Calibration B} {u v Q R M : ℝ} {f g : ℝ → ℝ}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}
variable (a : Good D N u Q f) (b : Good D N v R g)
    (su : s ≤ u) (sv : s ≤ v)

include a b su sv

theorem by_speed (r : R ≤ Q) (i : ℕ) :
    ∃ z, onSet 2 N f g (Icc 0 s ∩ block (cell B.T B.L0) i) z ≤ unit D := by
  have np := a.law.count
  have p := a.law.speed
  have t := kick_pos D
  have q := b.bound.trans (mul_le_mul_of_nonneg_left r t.le)
  have m : Real.sqrt (impulse N u f * impulse N v g) ≤ kick D * Q := by
    refine (Real.sqrt_le_sqrt (mul_le_mul a.bound q (impulse_nn np b.reg) (by positivity))).trans_eq ?_
    rw [← sq,Real.sqrt_sq (by positivity)]
  obtain ⟨z,h⟩ := a.choose su i
  have cc := half_pos D.cp
  refine ⟨z,(Mixed.one np (by norm_num : (0:ℝ) ≤ 2) a.reg b.reg
    (measurableSet_Icc.inter measurableSet_Icc)
    (inter_subset_left.trans (Icc_subset_Icc_right su))
    (inter_subset_left.trans (Icc_subset_Icc_right sv)) cc p h).trans ?_⟩
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add m q) (by positivity)) p.le).trans_eq ?_
  unfold unit
  field_simp
  ring

theorem uniform (i : ℕ) :
    ∃ z, onSet 2 N f g (Icc 0 s ∩ block (cell B.T B.L0) i) z ≤ unit D := by
  rcases le_total R Q with r|r
  · exact by_speed a b su sv r i
  obtain ⟨z,h⟩ := by_speed b a sv su r i
  exact ⟨z,(Mixed.swap ..).le.trans h⟩

theorem fee_eq {I : Set ℝ} (h : MeasurableSet I) (l : I ⊆ Icc 0 s) (z : ℝ) :
    (∫⁻ t in I, ENNReal.ofReal |t-z| * wordKernel 2 N s f g t) =
      ENNReal.ofReal (onSet 2 N f g I z) := by
  have np := a.law.count
  have m := l.trans (Icc_subset_Icc_right su)
  have j := l.trans (Icc_subset_Icc_right sv)
  unfold onSet
  rw [ofReal_integral_eq_lintegral_ofReal (Mixed.moment_int np a.reg b.reg m j _ _)]
  · refine setLIntegral_congr_fun h (fun t ht => ?_)
    rw [wordKernel,indicator_of_mem (l ht),ENNReal.ofReal_mul (abs_nonneg _)]
  filter_upwards [ae_restrict_mem (μ:=volume) h] with t ht
  unfold secantKernel
  positivity [a.law.pos _ (m ht),b.law.pos _ (j ht)]

end
end CoulombR12.Centres
