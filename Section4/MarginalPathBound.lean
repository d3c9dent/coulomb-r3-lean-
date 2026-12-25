import CoulombR3.Section4.MarginalPaths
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


lemma chosen_nonneg (B : ExtendedBackground) (a : Fin k → Fin n) (x : State n) :
    0 ≤ selected B a x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pathGap_sq (B : ExtendedBackground) (kn : k ≤ n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) :
    pathGap B kn x ^ 2 ≤ selected B (Fin.castLE kn) x := by
  have l : pathGap B kn x ≤ Real.sqrt (selected B (Fin.castLE kn) x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
    intro t
    let j := Fin.castLE kn i
    change ‖run x t j - B.Φ t (x j)‖ ≤ _
    rw [Prod.norm_def]
    apply le_trans _ (le_trans (error_le B np h j t.property) _)
    swap
    · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (chosen_nonneg ..)]
      exact Finset.single_le_sum (f:=fun i => score B (Fin.castLE kn i) x) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    unfold Rates.atTime
    apply le_trans _ (le_add_of_nonneg_right (norm_nonneg _))
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans_eq (Real.sq_sqrt (chosen_nonneg ..))

lemma on_event_markov [IsProbabilityMeasure μ] {H A : Set X} {f : X → ℝ}
    (m : MeasurableSet H) (h : ∀ x ∈ A ∩ H, d ≤ f x) (p : ∀ x, 0 ≤ f x)
    (i : IntegrableOn f H μ) (b : (∫ x in H, f x ∂μ) ≤ C) (dp : 0 < d) :
    μ.real A ≤ C/d + μ.real Hᶜ := by
  rw [←measureReal_inter_add_sdiff m]
  apply add_le_add _ (measureReal_mono (show A \ H ⊆ Hᶜ from fun _ hx => hx.2))
  apply (le_div_iff₀ dp).mpr
  rw [mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall p) i d).trans b)
  rw [measureReal_restrict_apply' m]
  apply mul_le_mul_of_nonneg_left _ dp.le
  exact measureReal_mono (fun x hx => ⟨h x hx,hx.2⟩)

theorem path_bound (G : Background.Solution a T) (kn : k ≤ n) (np : 0 < (n:ℝ))
    (C c ε : ℝ) (dp : 0 < δ) :
    (samples G.extended (Fin n)).real {x | δ ≤ pathGap G.extended kn x} ≤
      k * (n:ℝ)^(-1+ε)/δ^2 + (samples G.extended (Fin n)).real (event G.extended C c ε n)ᶜ := by
  rw [←scale_sq np]
  have g := good_scores G np C c ε (Fin.castLE kn)
  exact on_event_markov (event_m ..) (fun x a =>
    (pow_le_pow_left₀ dp.le a.1 2).trans (pathGap_sq _ kn np (event_safe a.2)))
    (chosen_nonneg _ _) g.1 g.2 (by positivity)

end
end CoulombR3.Section4.Marginal
