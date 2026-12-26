import CoulombR3.Section4.MarginalIndependence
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


def gap (x : ℝ) := Real.log (1+x)-x+x^2
def slopeGap (x : ℝ) := x*(1+2*x)/(1+x)

lemma gap_d (h : -(1/2:ℝ) ≤ b) : HasDerivAt gap (slopeGap b) b := by
  have l : 0 < 1+b := by linarith
  have a := ((((hasDerivAt_id' b).const_add 1).log l.ne').sub (hasDerivAt_id' b)).add
    ((hasDerivAt_id' b).pow 2)
  refine a.congr_deriv ?_
  unfold slopeGap
  push_cast
  field_simp
  ring

lemma log_estimate (a : ℝ) (h : |a| ≤ 1/2) :
    a-a^2 ≤ Real.log (1+a) := by
  suffices q : 0 ≤ gap a by unfold gap at q;linarith
  have e : gap 0 = 0 := by simp [gap]
  have w := (abs_le.mp h).1
  rcases lt_trichotomy 0 a with l|l|l
  · obtain ⟨s,hs,b⟩ := exists_hasDerivAt_eq_slope gap slopeGap l
      (fun _ hu => (gap_d (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun s hs => gap_d (by linarith [hs.1]))
    have d : 0 ≤ slopeGap s := div_nonneg (mul_nonneg hs.1.le (by linarith [hs.1]))
      (by linarith [hs.1])
    rw [b,e,sub_zero,sub_zero] at d
    simpa using (le_div_iff₀ l).mp d
  · rw [←l,e]
  obtain ⟨s,hs,b⟩ := exists_hasDerivAt_eq_slope gap slopeGap l
    (fun _ hu => (gap_d (w.trans hu.1)).continuousAt.continuousWithinAt)
    (fun _ hs => gap_d (w.trans hs.1.le))
  have d : slopeGap s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hs.2.le (by linarith [hs.1])) (by linarith [hs.1])
  rw [b,e,div_le_iff₀ (sub_pos.mpr l)] at d
  linarith

end
end CoulombR3.Section4.Marginal
