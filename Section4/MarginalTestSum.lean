import CoulombR3.Section4.MarginalLogMean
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

open ProbabilityTheory
variable {M N : Measure (State n)} {H : Set X}

def testSum (e : Partition n k m) (a r : ℝ) (A : Set (State k)) (x : State n) :=
  ∑ j, logTest a r A (block e j x)

lemma independent_unit [IsProbabilityMeasure ρ] (e : Partition n k m)
    (ha : |a| ≤ 1) (h : MeasurableSet A) (v : r = (copies ρ k).real A) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (testSum e a r A x)) ∂copies ρ n) = 1 := by
  subst r
  let f := trial a ((copies ρ k).real A) A
  have p (y) : 0 < f y := (trial_range measureReal_nonneg measureReal_le_one ha A y).1
  have b := test_product ρ e (trial_m a ((copies ρ k).real A) h).ennreal_ofReal
  rw [trial_unit ha h,one_pow] at b
  refine Eq.trans (lintegral_congr fun x => ?_) b
  rw [testSum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun _ _ => congrArg ENNReal.ofReal (Real.exp_log (p _))

lemma dominated_test [IsProbabilityMeasure ρ] (e : Partition n k m)
    (ha : |a| ≤ 1) (h : MeasurableSet A) (v : r = (copies ρ k).real A)
    (d : M ≤ ENNReal.ofReal (Real.exp K) • copies ρ n) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (testSum e a r A x)) ∂M) ≤ ENNReal.ofReal (Real.exp K) := by
  apply (lintegral_mono' d le_rfl).trans
  rw [lintegral_smul_measure,independent_unit e ha h v,smul_eq_mul,mul_one]

lemma mean_test (s : Exchangeable M) (kn : k ≤ n) (e : Partition n k m)
    (hm : MeasurableSet A) (i : Integrable (logTest a r A) (marginal kn M)) :
    Integrable (testSum e a r A) M ∧
    (∫ x, testSum e a r A x ∂M) = m * (∫ x, logTest a r A x ∂marginal kn M) := by
  have j (b : Fin m) (_ : b ∈ Finset.univ) :
      Integrable (fun x => logTest a r A (block e b x)) M :=
    ((block_preserve s kn e b).integrable_comp i.aestronglyMeasurable).mpr i
  refine ⟨integrable_finsetSum _ j,?_⟩
  unfold testSum
  rw [integral_finsetSum _ j]
  apply (Finset.sum_congr rfl (fun b _ => moved (block_preserve s kn e b) (logTest_m a r hm))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem product_test [IsProbabilityMeasure ρ] [IsProbabilityMeasure M]
    (s : Exchangeable M) (kn : k ≤ n) (e : Partition n k m)
    (h : MeasurableSet A) (d : M ≤ ENNReal.ofReal (Real.exp K) • copies ρ n) :
    (m:ℝ) * ((marginal kn M).real A - (copies ρ k).real A)^2 / 4 ≤ K := by
  have := marginal_prob (M:=M) kn
  let r := (copies ρ k).real A
  let a := (marginal kn M).real A - r
  have r₀ : 0 ≤ r := measureReal_nonneg
  have r₁ : r ≤ 1 := measureReal_le_one
  have ha : |a| ≤ 1 := (gap_le _ _ h).trans (tv_one _ _)
  obtain ⟨i,hi⟩ := mean_test s kn e h (logTest_int (a:=a) r₀ r₁ ha h)
  have u := exp_jensen i (dominated_test e ha h rfl d)
  rw [hi] at u
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (logTest_lower r₀ r₁ ha h rfl) (Nat.cast_nonneg m)).trans u

end
end CoulombR3.Section4.Marginal
