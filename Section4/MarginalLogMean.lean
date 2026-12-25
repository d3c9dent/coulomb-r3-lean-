import CoulombR3.Section4.MarginalTest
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

def logTest (a r : ℝ) (H : Set X) (x : X) := Real.log (trial a r H x)
lemma logTest_m (a r : ℝ) (m : MeasurableSet H) : Measurable (logTest a r H) :=
  (trial_m a r m).log

lemma logTest_bound (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (ha : |a| ≤ 1) (H : Set X) (x : X) :
    |logTest a r H x| ≤ 1 := by
  have h := half_tick r₀ r₁ ha H x
  have b := log_estimate _ h
  have v := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at v
  have l := trial_range r₀ r₁ ha H x
  have d := Real.log_le_sub_one_of_pos l.1
  unfold logTest trial at *
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h]

variable [IsProbabilityMeasure μ]

lemma logTest_int (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (ha : |a| ≤ 1) (m : MeasurableSet H) :
    Integrable (logTest a r H) μ :=
  Integrable.of_bound (logTest_m _ _ m).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (logTest_bound r₀ r₁ ha H x))

lemma logTest_lower (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (ha : |a| ≤ 1) (m : MeasurableSet H)
    (e : a = μ.real H-r) :
    a^2/4 ≤ ∫ x, logTest a r H x ∂μ := by
  have i := tick_int (μ:=μ) a r m
  have b (x : X) : tick a r H x ^ 2 ≤ a^2/4 := by
    have v := pow_le_pow_left₀ (abs_nonneg _) (tick_abs r₀ r₁ a H x) 2
    rw [sq_abs,div_pow,sq_abs] at v
    exact v.trans_eq (by norm_num)
  have l : MemLp (tick a r H) 2 μ :=
    MemLp.of_bound (tick_m _ _ m).aestronglyMeasurable (1/2)
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (half_tick r₀ r₁ ha H x))
  have v := integral_mono (i.sub l.integrable_sq) (logTest_int r₀ r₁ ha m)
    (fun x => log_estimate _ (half_tick r₀ r₁ ha H x))
  have w := integral_mono l.integrable_sq (integrable_const _) b
  simp only [integral_const,probReal_univ,one_smul] at w
  simp only [Pi.sub_apply,integral_sub i l.integrable_sq,tick_mean a r m,←e] at v
  linarith

lemma exp_jensen {f : X → ℝ} (i : Integrable f μ)
    (u : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ENNReal.ofReal (Real.exp C)) :
    (∫ x, f x ∂μ) ≤ C := by
  have m := (Real.continuous_exp.measurable.comp_aemeasurable i.aemeasurable).ennreal_ofReal
  have a := integrable_toReal_of_lintegral_ne_top m (u.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [comp_apply,ENNReal.toReal_ofReal (Real.exp_pos _).le] at a
  rw [←ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall fun x => (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at u
  exact Real.exp_le_exp.mp ((convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => trivial) i a).trans u)

end
end CoulombR3.Section4.Marginal
