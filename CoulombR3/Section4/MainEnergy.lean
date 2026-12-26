import CoulombR3.Section4.MainDensity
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

/-- Energies per unit mass, with the literal normalization of Section 4.2. -/
def kinN (x : State n) := (∑ i, ‖(x i).2‖^2) / (2*n)
def potN (x : State n) :=
  (∑ q : {p : Fin n × Fin n // p.1 < p.2}, ‖(x q.val.1).1 - (x q.val.2).1‖⁻¹) / (n:ℝ)^2

def kinLimit (g : PhasePoint → ℝ) :=
  (1/2:ℝ) * ∫ z : PhasePoint, ‖z.2‖^2*g z
def potLimit (g : PhasePoint → ℝ) :=
  (1/2:ℝ) * ∫ q : R3 × R3, rho g q.1 * rho g q.2 / ‖q.1-q.2‖

lemma kinetic_eq (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (hi : Integrable Energy.ke (phaseDensity (P.f t))) :
    Integrable (fun z : PhasePoint => ‖z.2‖^2*P.f t z) ∧
    (∫ z, Energy.ke z ∂phaseDensity (P.f t)) = kinLimit (P.f t) := by
  obtain ⟨j,e⟩ := weighted_integral (P.jet.slice ht).measurable (P.nonneg t ht) hi
  have g : (fun z : PhasePoint => P.f t z*Energy.ke z) =
      fun z => (1/2:ℝ)*(‖z.2‖^2*P.f t z) := by
    funext z
    unfold Energy.ke
    ring
  rw [g] at j e
  refine ⟨?_,e.trans (integral_const_mul ..)⟩
  exact (j.const_mul 2).congr (Eventually.of_forall fun z => by dsimp; ring)

lemma potential_eq (P : ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (hi : Integrable (uncurry Energy.pe) ((phaseDensity (P.f t)).prod (phaseDensity (P.f t)))) :
    Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖) ∧
    (1/2:ℝ) * (∫ q, Energy.pe q.1 q.2 ∂(phaseDensity (P.f t)).prod (phaseDensity (P.f t))) =
      potLimit (P.f t) := by
  have := probability_of_mass (P.nonneg t ht) (mass_one P ht)
  let g (q : R3 × R3) := ‖q.1-q.2‖⁻¹
  have m : Measurable g := by unfold g; fun_prop
  have u := (position_law P ht).prod (position_law P ht)
  have j := (u.integrable_comp m.aestronglyMeasurable).mp hi
  have e := Energy.moved u m
  let f (q : R3 × R3) := rho (P.f t) q.1 * rho (P.f t) q.2
  have c := (rho_c1 P ht).continuous.measurable
  have mf : Measurable f := (c.comp measurable_fst).mul (c.comp measurable_snd)
  have nn (q) : 0 ≤ f q := mul_nonneg (rho_nn P ht _) (rho_nn P ht _)
  have v : (spatial (P.f t)).prod (spatial (P.f t)) =
      volume.withDensity (fun q => ENNReal.ofReal (f q)) := by
    rw [spatial,prod_withDensity c.ennreal_ofReal c.ennreal_ofReal,Measure.volume_eq_prod R3 R3]
    simp only [f,ENNReal.ofReal_mul (rho_nn P ht _)]
  rw [v] at j e
  obtain ⟨a,b⟩ := weighted_integral mf nn j
  simp only [potLimit,div_eq_mul_inv]
  exact ⟨a,congrArg ((1/2:ℝ)*·) (e.trans b)⟩

end
end CoulombR3.Section4.Main
