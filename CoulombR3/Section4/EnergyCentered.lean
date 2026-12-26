import CoulombR3.Section4.EnergyDrift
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

def Second (μ : Measure X) (g : X → ℝ) (C : ℝ) :=
  Integrable (fun x => g x ^ 2) μ ∧ (∫ x, g x ^ 2 ∂μ) ≤ C

lemma centered [IsProbabilityMeasure μ] {g : X → ℝ} (mg : Measurable g)
    (hg : ∀ᵐ z ∂μ, |g z| ≤ C) : Second (copies μ n)
      (fun x => mean g x - ∫ z, g z ∂μ) (C^2/n) := by
  have l : MemLp g 2 μ := MemLp.of_bound mg.aestronglyMeasurable C
    (hg.mono fun _ h => (Real.norm_eq_abs _).le.trans h)
  refine ⟨((mean_l2 l n).sub (memLp_const (∫ z, g z ∂μ))).integrable_sq,?_⟩
  rw [mean_second l]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (variance_le_expectation_sq mg.aestronglyMeasurable).trans
  refine (integral_mono_ae l.integrable_sq (integrable_const (C^2)) ?_).trans_eq (by simp)
  exact hg.mono fun z h => (sq_abs (g z)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) h 2)

lemma fluct_zero (G : Background.Solution a T) (n : ℕ) [NeZero n] :
    Second (samples G.extended (Fin n)) (fun x => fluct G.extended x 0)
      (((1/2:ℝ)*G.extended.C0^2)^2/n) := by
  let B := G.extended
  have := prob (origin B)
  have e : refKin G.extended 0 = ke := funext (ref_zero G)
  unfold fluct
  rw [e]
  exact centered (μ:=law B 0) (n:=n) ke_m
    ((supports (origin B) : ∀ᵐ z ∂law B 0, ‖z‖ ≤ B.C0).mono fun _ h => ke_bound h)

lemma time_fibre {g : ℝ → X → ℝ} (m : Measurable (uncurry g)) (t : ℝ) :
    Measurable (g t) := m.comp measurable_prodMk_left

lemma slope_second (G : Background.Solution a T) (n : ℕ) [NeZero n] (ht : t ∈ Icc 0 T) :
    Second (samples G.extended (Fin n)) (slope G.extended t)
      ((G.extended.C0*G.extended.Emax)^2/n) := by
  let B := G.extended
  have := prob (origin B)
  have m := time_fibre (power_m G) t
  exact centered (μ:=law B 0) (C:=B.C0*B.Emax) (n:=n) m
    ((flow_ae (B:=B) ht).mono fun _ h => field_bound (B:=B) h t)

lemma averaged [IsProbabilityMeasure μ] {g : ℝ → X → ℝ} (m : Measurable (uncurry g))
    (h : ∀ t ∈ Icc 0 T, Second μ (g t) C) (hc : 0 ≤ C)
    (hT : (volume.restrict (Icc 0 T)).real univ ≤ 1) :
    Integrable (fun x => ∫ t in Icc 0 T, g t x ^ 2) μ ∧
    (∫ x, (∫ t in Icc 0 T, g t x ^ 2) ∂μ) ≤ C := by
  have i : Integrable (uncurry (fun t x => g t x ^ 2))
      ((volume.restrict (Icc 0 T)).prod μ) := by
    apply over_time (m.pow_const 2) (fun t ht => (h t ht).1) (C:=C)
    intro t ht
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (h t ht).2
  refine ⟨i.integral_prod_right,?_⟩
  rw [←integral_integral_swap i]
  refine (integral_mono_ae i.integral_prod_left (integrable_const C) ?_).trans (int_const_le hT hc)
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (h t ht).2

end
end CoulombR3.Section4.Energy
