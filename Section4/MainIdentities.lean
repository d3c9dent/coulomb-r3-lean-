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

/-- Integrability in the two continuum energy formulas is derived from the
classical solution, including the singular spatial kernel. -/
lemma continuum_integrals (h : (ofSolution G).Valid P) (ht : t ∈ Icc 0 T) :
    (Integrable (fun z : PhasePoint => ‖z.2‖^2 * P.f t z) ∧
      (ofSolution G).kinetic t = kinLimit (P.f t)) ∧
    (Integrable (fun q : R3 × R3 => rho (P.f t) q.1 * rho (P.f t) q.2 / ‖q.1-q.2‖) ∧
      (ofSolution G).potential t = potLimit (P.f t)) := by
  have i : Integrable Energy.ke ((ofSolution G).law t) :=
    Energy.kin_law (B:=G.extended) ht
  have j : Integrable (uncurry Energy.pe)
      (((ofSolution G).law t).prod ((ofSolution G).law t)) :=
    Energy.pe_int (B:=G.extended) ht
  unfold kinetic potential
  rw [law_eq h ht] at i j ⊢
  exact ⟨kinetic_eq P ht i,potential_eq P ht j⟩

lemma errors_eq (h : (ofSolution G).Valid P) (x : State n) (ht : t ∈ Icc 0 T) :
    (ofSolution G).errors x t = energyErrors P.f x t := by
  have e := continuum_integrals h ht
  rw [Evolution.errors,energyErrors,forward _ ht.1,e.1.2,e.2.2]
  rw [Energy.kinetic_formula,Energy.potential_formula]
  rfl

lemma actual_cost (h : (ofSolution G).Valid P) (np : 0 < n) (x : State n) (ht : t ∈ Icc 0 T) :
    (euclideanCosts (atoms (motion x t)) (phaseDensity (P.f t))).Nonempty ∧
    (ofSolution G).observed x t = W₂ P.f x t := by
  let _ : NeZero n := ⟨np.ne'⟩
  have hp : IsProbabilityMeasure ((ofSolution G).law t) := G.extended.hf_prob t ht
  have b : confined ((ofSolution G).law t) G.extended.C0 := supports (B:=G.extended) ht
  rw [Evolution.observed,W₂,forward _ ht.1,← law_eq h ht]
  exact wasserstein_eq (run x t) b

lemma combined_eq (h : (ofSolution G).Valid P) (np : 0 < n) (x : State n) (ht : t ∈ Icc 0 T) :
    Energy.combinedError G.extended x t = W₂ P.f x t ^ 2 + energyErrors P.f x t := by
  rw [← (actual_cost h np x ht).2,← errors_eq h x ht]
  rfl

lemma peak_eq (h : (ofSolution G).Valid P) (np : 0 < n) :
    ((ofSolution G).peak : State n → ℝ) = peakLoss P.f T :=
  funext fun x => same_sup fun _ ht => combined_eq h np x ht

lemma peak_bounded (h : (ofSolution G).Valid P) (e : P.f 0 = f₀) (np : 0 < n) :
    ∀ᵐ x ∂iid f₀ n, BddAbove ((fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) '' Icc 0 T) := by
  let _ : NeZero n := ⟨np.ne'⟩
  rw [← sample_eq h G.origin.2 e]
  filter_upwards [Energy.in_region G.extended n] with x hx
  have b := Energy.combined_bdd G (by exact_mod_cast np) hx
  rw [Set.EqOn.image_eq (show EqOn (Energy.combinedError G.extended x)
      (fun t => W₂ P.f x t ^ 2 + energyErrors P.f x t) (Icc 0 T)
      from fun _ ht => combined_eq h np x ht)] at b
  exact b

end
end CoulombR3.Section4.Main
