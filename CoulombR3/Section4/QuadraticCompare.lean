import CoulombR3.Section4.AveragesSplit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}

variable [NeZero n] [IsProbabilityMeasure ρ]

lemma compare_integrals {g : Fin n → ℝ} (v : confined ρ R)
    (l : ∀ i z, ‖z‖ ≤ R → sq (x i) z ≤ sq (y i) z + g i) :
    assign x ρ - assign y ρ ≤ (∑ i, g i)/n := by
  rw [sub_le_comm]
  apply le_csInf (assign_has y v)
  rintro _ ⟨π,p,_,rfl⟩
  rw [sub_le_iff_le_add,←uniform_integral,←p.intLeft (measurable_of_finite g)]
  have a := assign_finite x p v
  have b := assign_finite y p v
  have : Integrable (fun z => g z.1) π := by
    have : MeasurePreserving Prod.fst π (uniform n) := ⟨measurable_fst,p.left⟩
    exact (this.integrable_comp (measurable_of_finite g).aestronglyMeasurable).mpr
      Integrable.of_finite
  rw [←integral_add b this]
  apply (p.apply (f:=fun i => sq (x i)) (fun _ => sq_nn _) a).trans
  apply integral_mono_ae a (b.add this)
  filter_upwards [p.lift_right (show ∀ᵐ z ∂ρ, ‖z‖ ≤ R from v)] with z hz
  exact l z.1 z.2 hz

lemma one_site (v : confined ρ R) (u : ∀ i, ‖x i‖ ≤ R)
    (j : Fin n) (same : ∀ i, i ≠ j → x i = y i) :
    assign x ρ - assign y ρ ≤ 8*R^2/n := by
  have b : (∑ i : Fin n, if i=j then 8*R^2 else 0) = 8*R^2 := by simp
  rw [←b]
  apply compare_integrals v
  intro i z hz
  by_cases e : i = j
  · rw [ite_eq_left e]
    have d := sq_ball (u i) hz
    nlinarith [sq_nn (y i) z]
  rw [ite_eq_right e,same i e,add_zero]

lemma uniform_sq {x y z : PhasePoint} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L)
    (hz : ‖z‖ ≤ R) (h : ‖x-y‖ ≤ d) :
    sq x z ≤ sq y z + 4*(L+R)*d := by
  have b {a b c : R3} (l : ‖a‖ ≤ L) (r : ‖b‖ ≤ L) (s : ‖c‖ ≤ R) (w : ‖a-b‖ ≤ d) :
      ‖a-c‖^2 ≤ ‖b-c‖^2 + 2*(L+R)*d := by
    have p : ‖a-c‖-‖b-c‖ ≤ d := by linarith [norm_sub_le_norm_sub_add_norm_sub a b c]
    have q : ‖a-c‖+‖b-c‖ ≤ 2*(L+R) := by linarith [norm_sub_le a c,norm_sub_le b c]
    have v := (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ ‖a-c‖+‖b-c‖)).trans
      (mul_le_mul_of_nonneg_right q ((norm_nonneg _).trans w))
    nlinarith
  unfold sq
  linarith [b ((norm_fst_le x).trans hx) ((norm_fst_le y).trans hy)
    ((norm_fst_le z).trans hz) ((norm_fst_le (x-y)).trans h),
    b ((norm_snd_le x).trans hx) ((norm_snd_le y).trans hy)
    ((norm_snd_le z).trans hz) ((norm_snd_le (x-y)).trans h)]

end
end CoulombR3.Section4.Quadratic
