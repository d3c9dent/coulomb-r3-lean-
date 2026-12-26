import CoulombR3.Section4.MainPaths
import CoulombR3.Section4.MainObservables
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

/-- The same initial phase as in (A) starts the limiting characteristic. -/
def reference (hΦ : Continuous (uncurry Φ)) (T : ℝ) (z : PhasePoint) : Path T PhasePoint :=
  ⟨fun t => Φ t z,hΦ.comp (continuous_subtypeVal.prodMk continuous_const)⟩

def coupled (hΦ : Continuous (uncurry Φ)) (T : ℝ) (kn : k ≤ n) (x : State n) :=
  fun i : Fin k => reference hΦ T (x (Fin.castLE kn i))

def uniformError (hΦ : Continuous (uncurry Φ)) (T : ℝ) (kn : k ≤ n) (x : State n) :=
  ‖pathDistance (Marginal.paths T kn x) (coupled hΦ T kn x)‖

lemma reference_eq (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t) (hΦ : Continuous (uncurry Φ)) :
    reference hΦ T = F.characteristic := by
  funext z
  apply ContinuousMap.ext
  intro t
  change Φ t z = F.Φ t z
  rw [cons _ t.property]

lemma coupled_eq (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t) (hΦ : Continuous (uncurry Φ))
    (kn : k ≤ n) : coupled hΦ T kn = F.independent kn := by
  unfold coupled independent
  rw [reference_eq cons hΦ]

structure PathLimit (f₀ : PhasePoint → ℝ) (hΦ : Continuous (uncurry Φ)) (T : ℝ) (k : ℕ) : Prop where
  product : ∀ {n : ℕ} (kn : k ≤ n), MeasurePreserving (coupled hΦ T kn)
    (iid f₀ n) (copies ((phaseDensity f₀).map (reference hΦ T)) k)
  measurable : ∀ {n : ℕ} (kn : k ≤ n), Measurable (uniformError hΦ T kn)
  convergence : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n,
    (iid f₀ n).real {x | δ ≤ uniformError hΦ T kn x} < η

theorem fixed_paths (h : F.Valid P) (ht : 0 ≤ T) (e : P.f 0 = f₀)
    (hΦ : Continuous (uncurry Φ)) (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t)
    (kp : 0 < k) (q : F.Fixed k) : PathLimit f₀ hΦ T k := by
  have m : IsProbabilityMeasure (phaseDensity f₀) := by rw [← e]; exact P.prob
  constructor
  · intro n kn
    have a := q.independent kn
    rw [sample_eq h ht e,pathLaw,initial_eq h ht e] at a
    rw [coupled_eq cons hΦ kn,reference_eq cons hΦ]
    exact a
  · intro n kn
    unfold uniformError
    rw [coupled_eq cons hΦ kn]
    exact (pathDistance_meas.comp ((Marginal.paths_m T kn).prodMk
      (q.independent kn).measurable)).norm
  intro δ dp η ep
  have lp : 0 < Real.sqrt (2*(k:ℝ)) := by positivity
  filter_upwards [q.paths _ (div_pos dp lp) η ep] with n hn
  intro kn
  have a := hn kn
  rw [sample_eq h ht e] at a
  apply lt_of_le_of_lt _ a
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  apply (div_le_iff₀' lp).mpr
  change δ ≤ ‖pathDistance _ (coupled hΦ T kn x)‖ at hx
  rw [coupled_eq cons hΦ kn] at hx
  exact hx.trans (pathDistance_le ..)

end
end CoulombR3.Section4.Main
