import CoulombR3.Section4.MainEnergy
import CoulombR3.Section4.MainWasserstein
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

abbrev iid (f₀ : PhasePoint → ℝ) (n : ℕ) := copies (phaseDensity f₀) n

/-- In (i), the supremum is inside the sum and is taken separately for each label. -/
def meanSquare (Φ : ℝ → PhasePoint → PhasePoint) (T : ℝ) (x : State n) :=
  (∑ i, bulkSupOn (fun t =>
    (‖(motion x t i).1 - (Φ t (x i)).1‖ + ‖(motion x t i).2 - (Φ t (x i)).2‖)^2) T) / (n:ℝ)

def W₂ (f : ℝ → PhasePoint → ℝ) (x : State n) (t : ℝ) :=
  Real.sqrt (sInf (euclideanCosts (atoms (motion x t)) (phaseDensity (f t))))

def energyErrors (f : ℝ → PhasePoint → ℝ) (x : State n) (t : ℝ) :=
  |kinN (motion x t) - kinLimit (f t)| + |potN (motion x t) - potLimit (f t)|

def peakLoss (f : ℝ → PhasePoint → ℝ) (T : ℝ) (x : State n) :=
  bulkSupOn (fun t => W₂ f x t ^ 2 + energyErrors f x t) T

def variation (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ) (kn : k ≤ n) (t : ℝ) :=
  Marginal.tv (marginalLaw (phaseDensity f₀) kn t) (copies (phaseDensity (f t)) k)

lemma same_sup {g h : ℝ → ℝ} (e : ∀ t ∈ Icc 0 T, g t = h t) :
    bulkSupOn g T = bulkSupOn h T :=
  congrArg sSup (Set.EqOn.image_eq (show EqOn g h (Icc 0 T) from fun _ ht => e _ ht))

lemma squared_eq (x : State n) (cons : ∀ t ∈ Icc 0 T, F.Φ t = Φ t) :
    F.mse x = meanSquare Φ T x := by
  unfold mse meanSquare
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply same_sup
  intro t ht
  rw [label,forward _ ht.1,cons t ht]

lemma law_eq (h : F.Valid P) (ht : t ∈ Icc 0 T) :
    F.law t = phaseDensity (P.f t) := by rw [Evolution.law,h.fit t ht]

lemma initial_eq (h : F.Valid P) (tp : 0 ≤ T) (e : P.f 0 = f₀) :
    F.law 0 = phaseDensity f₀ := (law_eq h (left_mem_Icc.mpr tp)).trans (congrArg phaseDensity e)

lemma sample_eq (h : F.Valid P) (tp : 0 ≤ T) (e : P.f 0 = f₀) (n : ℕ) :
    F.ensemble n = iid f₀ n := by rw [ensemble,initial_eq h tp e]

lemma variation_eq (h : F.Valid P) (e : P.f 0 = f₀) (np : 0 < n) (kn : k ≤ n)
    (ht : t ∈ Icc 0 T) : F.distance kn t = variation f₀ P.f kn t := by
  rw [distance,variation,initial_eq h (ht.1.trans ht.2) e,law_eq h ht,marginal_eq _ np kn ht.1]

end
end CoulombR3.Section4.Main
