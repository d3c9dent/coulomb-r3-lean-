import CoulombR3.Section4.InitialWindowFormula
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


/-- A unit-mass radial layer entirely outside the unit ball. -/
def width (n : ℕ) : ℝ := 1 / (n+1:ℝ)
lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma thin : Tendsto (fun n => 2*width n) atTop (𝓝 0) := by
  simpa only [mul_zero] using (show Tendsto width atTop (𝓝 0) from
    tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2:ℝ)

def layer (n : ℕ) : ContDiffBump (1+width n) :=
  ⟨width n/2,width n,half_pos (width_pos n),half_lt_self (width_pos n)⟩
def shell (n : ℕ) : ℝ → ℝ := (layer n).normed volume

lemma shell_nn (n : ℕ) (r : ℝ) : 0 ≤ shell n r := (layer n).nonneg_normed _
lemma shell_int (n : ℕ) : Integrable (shell n) := (layer n).integrable_normed
lemma shell_mass (n : ℕ) : (∫ r, shell n r) = 1 := (layer n).integral_normed
lemma shell_c (n : ℕ) : Continuous (shell n) := (layer n).continuous_normed

lemma shell_range (h : shell n r ≠ 0) : 1 < r ∧ r < 1+2*width n := by
  have v : r ∈ Function.support ((layer n).normed volume) := h
  rw [ContDiffBump.support_normed_eq,mem_ball,Real.dist_eq,abs_lt] at v
  change -(width n) < r-(1+width n) ∧ r-(1+width n) < width n at v
  constructor <;> linarith

def cutoff (n : ℕ) (r : ℝ) := ∫ u in (0:ℝ)..r, shell n u

lemma cutoff_deriv (n : ℕ) (r : ℝ) : HasDerivAt (cutoff n) (shell n r) r :=
  intervalIntegral.integral_hasDerivAt_right ((shell_c n).intervalIntegrable ..)
    (shell_c n).stronglyMeasurable.stronglyMeasurableAtFilter (shell_c n).continuousAt

lemma cutoff_zero (n : ℕ) (h : r ≤ 1) : cutoff n r = 0 := by
  have e : ∀ x ∈ uIcc (0:ℝ) r, shell n x = 0 := by
    intro x hx
    have l := hx.2
    exact by_contra fun ne => (shell_range ne).1.not_ge (l.trans (max_le zero_le_one h))
  exact (intervalIntegral.integral_congr e).trans (by simp)

lemma cutoff_one (h : 1+2*width n ≤ r) : cutoff n r = 1 := by
  have := width_pos n
  rw [cutoff,intervalIntegral.integral_of_le (show 0 ≤ r by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero, shell_mass]
  exact fun y hy => by_contra fun ne => hy
    ⟨zero_lt_one.trans (shell_range ne).1,(shell_range ne).2.le.trans h⟩

lemma cutoff_bounds (n : ℕ) (h : 0 ≤ r) : 0 ≤ cutoff n r ∧ cutoff n r ≤ 1 := by
  rw [cutoff,intervalIntegral.integral_of_le h]
  exact ⟨integral_nonneg (shell_nn n),(setIntegral_le_integral (shell_int n)
    (Eventually.of_forall (shell_nn n))).trans_eq (shell_mass n)⟩

end
end CoulombR3.Section4.InitialWindow
