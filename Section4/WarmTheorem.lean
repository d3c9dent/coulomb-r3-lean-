import CoulombR3.Section4.WarmLoss
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


lemma occupied_volume (I : Initial) : 0 < volume {x | 0 < rho I.p x} := by
  obtain ⟨⟨x,v⟩,p⟩ := occupied I
  apply (isOpen_lt continuous_const (density_cont I)).measure_pos volume
  exact ⟨x,(density_pos I x).mpr ⟨v,lt_of_le_of_ne (I.nn _) (Ne.symm p)⟩⟩

lemma variance_positive (I : Initial) : 0 < ∫ z, penalty I (center I) z := by
  have i := penalty_center I
  rw [Measure.volume_eq_prod R3 R3] at i ⊢
  rw [integral_prod _ i,integral_pos_iff_support_of_nonneg
    (fun x => integral_nonneg fun v => penalty_nn I (center I) (x,v)) i.integral_prod_left]
  apply lt_of_lt_of_le (occupied_volume I) (measure_mono ?_)
  exact fun x h => (strict_local I x (center I x) h).ne'

/-- All measurable velocity fields are allowed, including those of
infinite quadratic cost. The minimum is attained, finite and positive. -/
theorem irreducible (I : Initial) :
    (⨅ W : R3 → R3, ⨅ _ : Measurable W, loss I W) = loss I (center I) ∧
    loss I (center I) = ENNReal.ofReal (∫ z, I.p z * ‖z.2-center I z.1‖^2) ∧
    0 < loss I (center I) ∧ loss I (center I) < ⊤ := by
  have l := loss_integral I (penalty_center I)
  refine ⟨le_antisymm (iInf₂_le (center I) (center_meas I))
    (le_iInf₂ fun _ m => loss_ge I m),l,?_,?_⟩
  · rw [l]
    exact ENNReal.ofReal_pos.mpr (variance_positive I)
  · rw [l]
    exact ENNReal.ofReal_lt_top

/-- The warm example with no axis of symmetry, with freely prescribed
positive scales and pairwise distinct spatial scales. -/
theorem warm_initial (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i) (distinct : Injective A) :
    let I := datum ha hd
    0 < normalization A D ∧ ¬Axial I.p ∧ 0 < (∫ z, penalty I (center I) z) ∧
      Global (phaseDensity I.p) ∧ 0 < T₀ I ∧
        ∀ T : ℝ, 0 < T → T ≤ T₀ I → Result I T :=
  ⟨constant_pos ha hd,no_axial ha hd distinct,variance_positive _,theorem_A _⟩

end
end CoulombR3.Section4.Warm
