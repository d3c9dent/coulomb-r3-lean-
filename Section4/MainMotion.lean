import CoulombR3.Section4.MainReversal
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

/-- Equation (A), with the diagonal removed exactly as in the manuscript. -/
def acceleration (x : State n) (i : Fin n) : R3 :=
  (1 / (n:ℝ)) • ∑ j ∈ Finset.univ.erase i, coulombK ((x i).1 - (x j).1)

lemma rhs_label (x : State n) (i : Fin n) :
    Particles.rhs x i = ((x i).2,acceleration x i) := by
  have e := Finset.add_sum_erase Finset.univ (fun j => coulombK (diff x i j)) (Finset.mem_univ i)
  rw [show coulombK (diff x i i) = 0 by simp [diff,coulombK],zero_add] at e
  rw [Particles.rhs,acceleration,one_div,← e]
  rfl

structure SolvesA (x : State n) : Prop where
  start : motion x 0 = x
  agrees : ∀ t : ℝ, 0 ≤ t → motion x t = run x t
  ode : ∀ t : ℝ, ∀ i : Fin n, HasDerivAt (fun s => motion x s i)
    ((motion x t i).2,acceleration (motion x t) i) t
  collision_free : ∀ t : ℝ, ∀ i j : Fin n, i ≠ j →
    0 < ‖(motion x t i).1 - (motion x t j).1‖

theorem solvesA (hn : 0 < (n:ℝ)) (hx : x ∈ Particles.safe 0) : SolvesA x := by
  refine ⟨(forward x le_rfl).trans (run_spec hn hx).1,fun _ h => forward x h,?_,?_⟩
  · intro t i
    rw [← rhs_label]
    exact hasDerivAt_pi.mp (derivative hn hx t) i
  intro t
  change motion x t ∈ Particles.safe 0
  rcases le_total 0 t with h|h
  · rw [forward _ h]
    exact safe_run hn hx h
  rw [backward hn hx h]
  exact reverse_safe (safe_run hn (reverse_safe hx) (neg_nonneg.mpr h))

theorem almost_sure_motion (I : Initial) (n : ℕ) (np : 0 < n) :
    ∀ᵐ x ∂copies (phaseDensity I.p) n, SolvesA x := by
  filter_upwards [global_motion I n np] with x hx
  have h := (hx.2.2 0 (mem_Ici.mpr le_rfl)).2.2.2
  rw [hx.1] at h
  exact solvesA (by exact_mod_cast np) h

end
end CoulombR3.Section4.Main
