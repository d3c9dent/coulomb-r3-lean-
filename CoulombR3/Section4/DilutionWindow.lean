import CoulombR3.Section4.DilutionDecay
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Dilution
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow CoulombR3.Section4.Units
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I J : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ} {α β : ℝ}


lemma volume_cap (I : Initial) (bp : 0 < b) (R : ℝ) :
    vol (transformed I bp R) ≤ ballVol (b*speed I+1) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (speed_nn _) zero_le_one) (add_le_add_left (speed_cap I bp R) _) 3) (by positivity)

lemma small_product (I : Initial) (bp : 0 < b) (g : Initial → ℝ)
    (p : ∀ J, 0 ≤ g J) (h : Tendsto (fun R => g (transformed I bp R)) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun R => c*vol (transformed I bp R)*g (transformed I bp R)) atTop (𝓝 0) := by
  have v := h.const_mul (ballVol (b*speed I+1))
  rw [mul_zero] at v
  have d : Tendsto (fun R => vol (transformed I bp R)*g (transformed I bp R)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => mul_nonneg (vol_pos _).le (p _))
      (fun R => mul_le_mul_of_nonneg_right (volume_cap I bp R) (p _)) v
  simpa only [mul_assoc,mul_zero] using d.const_mul c

lemma force_slope (I : Initial) (bp : 0 < b) :
    Tendsto (fun R => force (transformed I bp R)) atTop (𝓝 1) ∧
    Tendsto (fun R => slope (transformed I bp R)) atTop (𝓝 2) := by
  have a := small_product I bp height (fun _ => (height_pos _).le) (small_height I bp) (4*Real.pi)
  have d := small_product I bp grad (fun _ => (grad_pos _).le) (small_grad I bp) (8*Real.pi)
  constructor
  · have j := a.const_add 1
    rw [add_zero] at j
    exact j
  · have j := (a.const_add 2).add d
    rw [add_zero,add_zero] at j
    exact j

lemma window_limit (I : Initial) (bp : 0 < b) :
    Tendsto (fun R => T₀ (transformed I bp R)) atTop (𝓝 (lengthOf 1 2)) := by
  obtain ⟨m,h⟩ := force_slope I bp
  have a := (tendsto_const_nhds (x:=(1:ℝ))).div (m.const_mul 2) (by norm_num)
  have d := (tendsto_const_nhds (x:=Real.log 2)).div ((h.const_add 1).const_mul 2) (by norm_num)
  have c := (tendsto_const_nhds (x:=(1:ℝ))).div (h.sqrt.const_mul 8) (by positivity)
  exact a.min (d.min c)

theorem explicit_limit (I : Initial) (bp : 0 < b) :
    Tendsto (fun R => T₀ (transformed I bp R)) atTop
      (𝓝 (min (1/2) (min (Real.log 2/6) (1/(8*Real.sqrt 2))))) ∧
    (1:ℝ)/32 < min (1/2) (min (Real.log 2/6) (1/(8*Real.sqrt 2))) := by
  constructor
  · convert window_limit I bp using 2
    norm_num [lengthOf]
  · refine lt_min (by norm_num) (lt_min ?_ ?_)
    · linarith [Real.log_two_gt_d9]
    · exact one_div_lt_one_div_of_lt (by positivity)
        (by linarith [(Real.sqrt_lt' (show (0:ℝ) < 4 by norm_num)).mpr (by norm_num : (2:ℝ)<4^2)])

end
end CoulombR3.Section4.Dilution
