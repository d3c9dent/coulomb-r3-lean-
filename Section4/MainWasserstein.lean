import CoulombR3.Section4.MainMotion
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

/-- The empirical probability in (A). -/
def atoms (x : State n) : Measure PhasePoint :=
  (n:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

lemma empirical_atoms (x : State n) : empirical x = atoms x := by
  have m := measurable_of_finite x
  rw [empirical,Quadratic.uniform,Measure.map_smul _ m.aemeasurable,Measure.count,
    Measure.map_sum m.aemeasurable,Measure.sum_fintype]
  simp only [atoms,Measure.map_dirac]

/-- All transport plans, using the squared Euclidean norm in six dimensions. -/
def euclideanCosts (ρ σ : Measure PhasePoint) : Set ℝ :=
  {a | ∃ π : Measure (PhasePoint × PhasePoint),
    π.map Prod.fst = ρ ∧ π.map Prod.snd = σ ∧
    a = ∫ q, ‖InitialWindow.lift (q.1-q.2)‖^2 ∂π}

lemma cost_eq (z w : PhasePoint) : ‖InitialWindow.lift (z-w)‖^2 = sq z w :=
  euclidean (z-w)

lemma plan_integrable [NeZero n] (h : confined ρ R)
    {γ : Measure (PhasePoint × PhasePoint)}
    (p : Plan (empirical x) ρ γ) : Integrable (uncurry sq) γ :=
  plan_finite (R:=‖x‖) (S:=R) (u:=id) (v:=id) p measurable_id measurable_id
    (empirical_ball x) h

/-- Compactness of the continuum support and finiteness of the empirical
support make every coupling admissible, including for repeated atoms. -/
lemma all_costs [NeZero n] (x : State n) (h : confined ρ R) :
    costs sq (empirical x) ρ = euclideanCosts (atoms x) ρ := by
  rw [← empirical_atoms]
  ext a
  constructor
  · rintro ⟨γ,p,_,rfl⟩
    exact ⟨γ,p.left,p.right,integral_congr_ae
      (Eventually.of_forall fun q => (cost_eq q.1 q.2).symm)⟩
  rintro ⟨γ,l,r,rfl⟩
  have b : Plan (empirical x) ρ γ := ⟨l,r⟩
  exact ⟨γ,b,plan_integrable h b,integral_congr_ae
    (Eventually.of_forall fun q => cost_eq q.1 q.2)⟩

lemma wasserstein_eq [NeZero n] (x : State n) [IsProbabilityMeasure ρ] (h : confined ρ R) :
    (euclideanCosts (atoms x) ρ).Nonempty ∧
    w2 (empirical x) ρ = Real.sqrt (sInf (euclideanCosts (atoms x) ρ)) := by
  rw [← all_costs x h]
  exact ⟨w2_has x h,rfl⟩

/-- The unconditioned law of the first k labels of the same dynamics as (A). -/
def marginalLaw (ρ : Measure PhasePoint) (kn : k ≤ n) (t : ℝ) :=
  (copies ρ n).map (fun x i => motion x t (Fin.castLE kn i))

lemma marginal_eq (ρ : Measure PhasePoint) (np : 0 < n) (kn : k ≤ n) (ht : 0 ≤ t) :
    Marginal.trueLaw ρ kn t = marginalLaw ρ kn t := by
  rw [Marginal.trueLaw,Marginal.marginal,Marginal.evolve,
    Measure.map_map (Marginal.first_m kn) (run_meas (by exact_mod_cast np) ht)]
  simp only [marginalLaw,forward _ ht]
  rfl

end
end CoulombR3.Section4.Main
