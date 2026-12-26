import CoulombR3.Section4.MarginalLog
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}

variable {H : Set X} {ξ : Measure X}

def tick (a r : ℝ) (H : Set X) (x : X) := (a/2) * (H.indicator 1 x - r)
def trial (a r : ℝ) (H : Set X) (x : X) := 1 + tick a r H x

lemma indicator_value (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (H : Set X) (x : X) :
    |(H.indicator 1 x:ℝ)-r| ≤ 1 := by
  by_cases h : x ∈ H
  · rw [indicator_of_mem h,Pi.one_apply,abs_le]
    constructor <;> linarith
  rw [indicator_of_notMem h,abs_le]
  constructor <;> linarith

lemma tick_abs (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (a : ℝ) (H : Set X) (x : X) :
    |tick a r H x| ≤ |a|/2 := by
  rw [tick,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (indicator_value r₀ r₁ H x)

lemma half_tick (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (ha : |a| ≤ 1) (H : Set X) (x : X) :
    |tick a r H x| ≤ 1/2 :=
  (tick_abs r₀ r₁ a H x).trans (div_le_div_of_nonneg_right ha (by norm_num))

lemma trial_range (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (ha : |a| ≤ 1) (H : Set X) (x : X) :
    0 < trial a r H x ∧ trial a r H x ≤ 2 := by
  unfold trial
  constructor <;> linarith [abs_le.mp (half_tick r₀ r₁ ha H x)]

lemma tick_m (a r : ℝ) (m : MeasurableSet H) : Measurable (tick a r H) :=
  measurable_const.mul ((measurable_const.indicator m).sub measurable_const)
lemma trial_m (a r : ℝ) (m : MeasurableSet H) : Measurable (trial a r H) :=
  measurable_const.add (tick_m _ _ m)

lemma tick_int [IsProbabilityMeasure μ] (a r : ℝ) (m : MeasurableSet H) :
    Integrable (tick a r H) μ :=
  (((integrable_const (1:ℝ)).indicator m).sub (integrable_const r)).const_mul _

lemma tick_mean [IsProbabilityMeasure μ] (a r : ℝ) (m : MeasurableSet H) :
    (∫ x, tick a r H x ∂μ) = (a/2)*(μ.real H - r) := by
  have i : Integrable (H.indicator (1:X → ℝ)) μ := (integrable_const _).indicator m
  unfold tick
  rw [integral_const_mul,integral_sub i (integrable_const _),integral_indicator_one m]
  simp

lemma trial_unit [IsProbabilityMeasure μ] (ha : |a| ≤ 1) (m : MeasurableSet H) :
    (∫⁻ x, ENNReal.ofReal (trial a (μ.real H) H x) ∂μ) = 1 := by
  have i : Integrable (trial a (μ.real H) H) μ :=
    (integrable_const _).add (tick_int a _ m)
  rw [←ofReal_integral_eq_lintegral_ofReal i
    (Eventually.of_forall fun x => (trial_range measureReal_nonneg measureReal_le_one ha H x).1.le)]
  unfold trial
  rw [integral_add (integrable_const _) (tick_int a _ m),tick_mean a _ m]
  simp

end
end CoulombR3.Section4.Marginal
