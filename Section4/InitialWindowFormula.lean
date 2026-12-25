import CoulombR3.Section4.InitialWindowSize
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


/-- Constants A, M and H and the exact length in (C). -/
def vol (I : Initial) := ballVol (speed I+1)
def force (I : Initial) := 1 + 4*Real.pi*vol I*height I
def slope (I : Initial) := 2 + 4*Real.pi*vol I*height I + 8*Real.pi*vol I*grad I
def lengthOf (M H : ℝ) :=
  min (1/(2*M)) (min (Real.log 2/(2*(1+H))) (1/(8*Real.sqrt H)))
def T₀ (I : Initial) := lengthOf (force I) (slope I)

lemma vol_pos (I : Initial) : 0 < vol I := by
  have := speed_nn I
  unfold vol ballVol
  positivity

lemma force_one (I : Initial) : 1 ≤ force I := by
  have := height_pos I
  have := vol_pos I
  unfold force
  exact le_add_of_nonneg_right (by positivity)

lemma force_pos (I : Initial) : 0 < force I := zero_lt_one.trans_le (force_one I)

lemma slope_two (I : Initial) : 2 ≤ slope I := by
  have := vol_pos I
  have := height_pos I
  have := grad_pos I
  unfold slope
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma slope_pos (I : Initial) : 0 < slope I := zero_lt_two.trans_le (slope_two I)

lemma positive (I : Initial) : 0 < T₀ I := by
  have := force_pos I
  have := slope_pos I
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold T₀ lengthOf
  positivity

lemma half (I : Initial) : T₀ I ≤ 1/2 := by
  have := force_one I
  exact le_trans (min_le_left ..) (one_div_le_one_div_of_le (by norm_num) (by linarith))

lemma inc (ht : t ≤ T₀ I) : force I*t ≤ 1/2 := by
  have e := (le_div_iff₀ (show 0 < 2*force I by have := force_pos I; positivity)).mp
    (ht.trans (min_le_left ..))
  linarith

lemma log_bound (ht : t ≤ T₀ I) : (1+slope I)*t ≤ Real.log 2 / 2 := by
  have e := (le_div_iff₀ (show 0 < 2*(1+slope I) by have := slope_pos I; positivity)).mp
    (ht.trans ((min_le_right ..).trans (min_le_left ..)))
  linarith

lemma improve (ht : t ≤ T₀ I) :
    grad I * Real.exp ((1+slope I)*t) ≤ Real.sqrt 2*grad I := by
  rw [mul_comm (grad I),Real.sqrt_eq_rpow,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [log_bound ht]))
    (grad_pos I).le

lemma strict_grad (I : Initial) : Real.sqrt 2*grad I < 2*grad I :=
  mul_lt_mul_of_pos_right (by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]) (grad_pos I)

lemma square (ht : t ≤ T₀ I) (hp : 0 ≤ t) : slope I*t^2 ≤ 1/64 := by
  have u := slope_pos I
  have e := (le_div_iff₀ (show 0 < 8*Real.sqrt (slope I) by positivity)).mp
    (ht.trans ((min_le_right ..).trans (min_le_right ..)))
  have s := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,mul_pow,Real.sq_sqrt u.le] at s
  linarith

end
end CoulombR3.Section4.InitialWindow
