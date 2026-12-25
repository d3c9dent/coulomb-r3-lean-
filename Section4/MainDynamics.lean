import CoulombR3.Section4.MainVlasov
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

/-- Equation (B) and the characteristic coupling. All statements refer to
one density and one flow on the entire initial interval. -/
structure Dynamics (f₀ : PhasePoint → ℝ) (P : ClassicalDensity T)
    (Φ : ℝ → PhasePoint → PhasePoint) : Prop where
  initial : P.f 0 = f₀
  smooth : Tower.smoothSolution P
  unique : ∀ Q : Tower.First T, Q.f 0 = f₀ → ∀ t ∈ Icc 0 T, P.f t = Q.f t
  mass : ∀ t ∈ Icc 0 T, (∫ z, P.f t z) = 1
  poisson : ∀ t ∈ Icc 0 T, ∀ y, Integrable (fun u => rho (P.f t) u • coulombK (y-u)) ∧
    selfField P.f t y = field P.f t y
  vlasov : ∀ t ∈ Icc 0 T, ∀ z : PhasePoint,
    ∃ D : (ℝ × PhasePoint) →L[ℝ] ℝ,
      HasFDerivWithinAt (uncurry P.f) D (Icc 0 T ×ˢ univ) (t,z) ∧
      D (1,0) + D (0,z.2,0) + D (0,0,field P.f t z.1) = 0
  start : ∀ z, Φ 0 z = z
  ode : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => Φ s z)
    ((Φ t z).2,field P.f t (Φ t z).1) (Icc 0 T) t
  transport : ∀ t ∈ Icc 0 T,
    MeasurePreserving (Φ t) (phaseDensity f₀) (phaseDensity (P.f t))
  energy_integrable : ∀ t ∈ Icc 0 T,
    Integrable (fun z : PhasePoint => ‖z.2‖^2 * P.f t z) ∧
    Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖)
  costs_exist : ∀ n : ℕ, 0 < n → ∀ x : State n, ∀ t ∈ Icc 0 T,
    (euclideanCosts (atoms (motion x t)) (phaseDensity (P.f t))).Nonempty

theorem dynamics (I : Initial) (h : (ofSolution G).Valid P) (tp : 0 < T)
    (e : P.f 0 = I.p) (s : Tower.smoothSolution P) :
    Dynamics I.p P (ofSolution G).Φ := by
  refine ⟨e,s,Tower.unique I P tp e,fun _ ht => mass_one P ht,
    fun _ ht => convolution P ht,fun _ ht => equation_B P ht,h.start,?_,?_,?_,
    fun _ np x _ ht => (actual_cost h np x ht).1⟩
  · intro t ht z
    rw [← (convolution P ht _).2]
    exact characteristic_ode h z ht
  · intro t ht
    have r := h.transport t ht
    rw [initial_eq h tp.le e,law_eq h ht] at r
    exact r
  intro t ht
  have u := continuum_integrals h ht
  exact ⟨u.1.1,u.2.1⟩

end
end CoulombR3.Section4.Main
