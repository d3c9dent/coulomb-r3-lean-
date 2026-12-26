import CoulombR3.Section4.InitialWindowEstimates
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


open Picard.Box
lemma phase_lip (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (h : P.D₀ t ≤ H) (z w : PhasePoint) :
    ‖lift (vector P.f t z - vector P.f t w)‖ ≤ (1+H)*‖lift (z-w)‖ := by
  have p := (gradient_nn P ht).trans h
  have a : ‖selfField P.f t z.1-selfField P.f t w.1‖ ≤ H*‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (P.de t ht x).hasFDerivWithinAt) (fun x _ => (P.bd t ht x).trans h)
      convex_univ (mem_univ _) (mem_univ _)
  have b := a.trans (mul_le_mul_of_nonneg_left (fst_le (z-w)) p)
  let e := vector P.f t z - vector P.f t w
  calc ‖lift e‖
    _ ≤ ‖e.1‖ + ‖e.2‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [euclidean]
      nlinarith [mul_nonneg (norm_nonneg e.1) (norm_nonneg e.2)]
    _ ≤ ‖lift (z-w)‖ + H*‖lift (z-w)‖ := add_le_add (snd_le (z-w)) b
    _ = _ := by ring

lemma step_int (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z : PhasePoint) : IntervalIntegrable (fun r =>
      vector P.f r ((trajectories P ht).atPhase z r)) volume t s :=
  (((mild P).toBox.vi _ ((trajectories P ht).continuousOn z)).mono_set
    (uIcc_subset_Icc ht hs)).intervalIntegrable

lemma speed_step (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z : PhasePoint) (b : ∀ r ∈ uIcc t s, ∀ x, ‖selfField P.f r x‖ ≤ M) :
    ‖z.2‖ ≤ ‖((trajectories P ht).atPhase z s).2‖ + M*|s-t| := by
  let U := trajectories P ht
  have a := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (U.equation z s hs)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ (step_int P ht hs z)] at a
  have j : ‖((U.atPhase z s).2 - z.2)‖ ≤ M*|s-t| := by
    rw [show (U.atPhase z s).2 - z.2 = _ from sub_eq_iff_eq_add'.mpr a]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr => b r (uIoc_subset_uIcc hr) _)
  rw [norm_sub_rev] at j
  exact (norm_le_norm_sub_add z.2 (U.atPhase z s).2).trans
    ((add_le_add_left j _).trans_eq (add_comm ..))

end
end CoulombR3.Section4.InitialWindow
