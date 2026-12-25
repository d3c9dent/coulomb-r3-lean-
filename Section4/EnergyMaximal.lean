import CoulombR3.Section4.EnergyCentered
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}

open ProbabilityTheory TreeVolume
variable [NeZero n]

def fluctCap (B : ExtendedBackground) :=
  2 * (((1/2:ℝ)*B.C0^2)^2 + (B.C0*B.Emax)^2)

lemma Second.dominated {f g w : X → ℝ} (h : Second μ f C) (i : Integrable g μ)
    (b : (∫ x, g x ∂μ) ≤ D) (m : Measurable w)
    (e : ∀ x, w x ^ 2 ≤ 2*(f x ^ 2 + g x)) :
    Second μ w (2*(C+D)) := by
  have j := (h.1.add i).const_mul (2:ℝ)
  have a : Integrable (fun x => w x ^ 2) μ :=
    j.mono' (m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans (e x))
  refine ⟨a,(integral_mono a j e).trans ?_⟩
  simp only [integral_const_mul,Pi.add_apply,integral_add h.1 i]
  exact mul_le_mul_of_nonneg_left (add_le_add h.2 b) (by norm_num)

theorem worst_second (G : Background.Solution a T) (n : ℕ) [NeZero n] :
    Second (samples G.extended (Fin n)) (worst G.extended) (fluctCap G.extended/n) := by
  let B := G.extended
  have h := averaged (slope_m G n) (fun _ ht => slope_second G n ht)
    (by positivity) (interval_mass B)
  rw [fluctCap,mul_div_assoc,add_div]
  exact (fluct_zero G n).dominated (g:=drift B) h.1 h.2 (worst_m G n) (worst_sq G)

lemma Second.tail [IsFiniteMeasure μ] {g : X → ℝ} (h : Second μ g C) (hd : 0 < d) :
    μ.real {x | ¬g x ≤ d} ≤ C/d^2 := by
  apply (le_div_iff₀ (by positivity : 0 < d^2)).mpr
  rw [mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) h.1 (d^2)).trans h.2)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun x hx =>
    pow_le_pow_left₀ hd.le (lt_of_not_ge hx).le 2) (sq_nonneg _)

theorem worst_high (G : Background.Solution a T) (h : 0 < 1+2*b) :
    High G.extended (fun n x => worst G.extended x ≤ (n:ℝ)^b) := by
  refine High.realBound (Decay.power (by unfold fluctCap; positivity : 0 ≤ fluctCap G.extended) h) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n en
  have np : 0 < (n:ℝ) := by exact_mod_cast en
  let : NeZero n := ⟨en.ne'⟩
  exact ((worst_second G n).tail (show 0 < (n:ℝ)^b by positivity)).trans_eq
    (quotient_square np _ _)

lemma pot_high (B : ExtendedBackground) (h : 0 < 1+2*b) :
    High B (fun n x => |pot x - (potF B 0 - potF B 0/n)| ≤ (n:ℝ)^b) := by
  have w := chebyshev (B:=B) (F:=fun _ => pot) (C:=momentCap B 2)
    (by simpa using (variance_nonneg _ _).trans (pot_var B 1)) h (Eventually.of_forall fun n => ⟨pot_l2 B n,pot_var B n⟩)
  apply w.mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n en x hx
  let : NeZero n := ⟨en.ne'⟩
  exact (pot_expectation B n) ▸ hx

end
end CoulombR3.Section4.Energy
