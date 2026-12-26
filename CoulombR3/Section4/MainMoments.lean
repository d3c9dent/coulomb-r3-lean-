import CoulombR3.Section4.MainIdentities
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Main
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution InitialWindow Quadratic Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {F : Evolution T} {G : Solution a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

variable {f₀ : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
  {Φ : ℝ → PhasePoint → PhasePoint} {hΦ : Continuous (uncurry Φ)}

/-- The moment estimate is valid for each positive particle number, including
the finitely many sizes before any asymptotic probability bound becomes useful. -/
lemma peak_mem (G : Solution a T) (np : 0 < n) (p1 : 1 ≤ p) (p3 : p < 3) :
    MemLp (ofSolution G).peak (ENNReal.ofReal p) ((ofSolution G).ensemble n) := by
  let _ : NeZero n := ⟨np.ne'⟩
  have m := Energy.peak_meas G n
  have b := Energy.peak_cap G n
  have i := Energy.dominated_initial G.extended m (Energy.coeff_pos G.extended).le p1 p3
    (b.mono fun _ e => (Real.norm_of_nonneg e.1).le.trans e.2)
  exact (Energy.lp_real m (zero_lt_one.trans_le p1)).mpr i.1

structure MomentLimit (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ) (T p : ℝ) : Prop where
  bounded : ∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n,
    BddAbove ((fun t => W₂ f x t ^ 2 + energyErrors f x t) '' Icc 0 T)
  member : ∀ n : ℕ, 0 < n → MemLp (peakLoss f T) (ENNReal.ofReal p) (iid f₀ n)
  integral : Tendsto (fun n => ∫ x, ‖peakLoss f T x‖^p ∂iid f₀ n) atTop (𝓝 0)
  norm : Tendsto (fun n => eLpNorm (peakLoss f T) (ENNReal.ofReal p) (iid f₀ n)) atTop (𝓝 0)

theorem moments (h : (ofSolution G).Valid P) (e : P.f 0 = f₀)
    (p1 : 1 ≤ p) (p3 : p < 3) (q : (ofSolution G).PowerLimit p) :
    MomentLimit f₀ P.f T p := by
  refine ⟨fun _ np => peak_bounded h e np,?_,q.2.1.congr' ?_,q.2.2.congr' ?_⟩
  · intro n np
    rw [← sample_eq h G.origin.2 e,← peak_eq h np]
    exact peak_mem G np p1 p3
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    rw [sample_eq h G.origin.2 e,peak_eq h np]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [sample_eq h G.origin.2 e,peak_eq h np]

end
end CoulombR3.Section4.Main
