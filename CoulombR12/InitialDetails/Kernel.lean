import CoulombR12.InitialDetails.Moment

/-! Markov inequality gives the leaf probability for every real threshold exponent, with no loss in p. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Start
open SimpleGraph
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V}
    {F : ExtendedBackground} {N R C A b p s t x σ : ℝ} {n j k : ℕ}
set_option synthInstance.maxSize 8192

lemma inverse (hn : 3 ≤ N) (x p : ℝ) :
    (N^(1+x))^p * N^(-p*(1+x)) = 1 := by
  have n : 0 < N := by linarith
  rw [← Real.rpow_mul n.le,←Real.rpow_add n,show (1+x)*p + -p*(1+x)=0 by ring,
    Real.rpow_zero]

lemma level_le (hn : 3 ≤ N) (x : ℝ) : N^(1+x) ≤ level N x := by
  have n : 0 < N := by linarith
  rw [level,Real.rpow_add n,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right n.le (one_lt_log_of_three_le hn).le) (by positivity)

lemma point (F : ExtendedBackground) (hn : 3 ≤ N) (ha : 0 < A) (hp : 0 < p) (x : ℝ) (z : Pt) :
    exceed F N A (level N x) z ≤ moment F N A p z * ENNReal.ofReal (N^(-p*(1+x))) := by
  have n : 0 < N := by linarith
  unfold exceed
  split
  next e =>
    have a := Real.rpow_le_rpow (by positivity) ((level_le hn x).trans e) hp.le
    rw [moment,← ENNReal.ofReal_mul (Real.rpow_nonneg (energy_nn F N ha z) _)]
    exact ENNReal.one_le_ofReal.mpr
      ((inverse hn x p).ge.trans (mul_le_mul_of_nonneg_right a (by positivity)))
  exact bot_le

def kernel (F : ExtendedBackground) (hn : 3 ≤ N) (ha : 0 < A)
    (hp : 0 < p) (ht : 2*p < 3) (x : ℝ) : Kernel F where
  f := exceed F N A (level N x)
  meas := exceed_meas F N A _
  even z := by simp [exceed,energy_neg]
  price := ENNReal.ofReal (fee F A p * N^(-p*(1+x)))
  one z := by
    have m : Measurable (fun y : Pt => moment F N A p (z-y)) :=
      (moment_meas F N A p).comp (measurable_const.sub measurable_id)
    refine (lintegral_mono (fun y => point F hn ha hp x (z-y))).trans ?_
    rw [lintegral_mul_const _ m,ENNReal.ofReal_mul (fee_nn F ha p)]
    exact mul_le_mul_left (row F N ha hp ht z) _

end
end CoulombR12.InitialDetails
