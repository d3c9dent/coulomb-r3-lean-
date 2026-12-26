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

/-- Parts (i) and (ii) are quantified on a single measurable event. -/
structure OnEvent (f : ℝ → PhasePoint → ℝ) (Φ : ℝ → PhasePoint → PhasePoint)
    (T ε c C : ℝ) (x : State n) : Prop where
  solution : SolvesA x
  trajectory : meanSquare Φ T x ≤ (n:ℝ)^(-1+ε)
  wasserstein : ∀ t ∈ Icc 0 T,
    c*(n:ℝ)^(-(1/6:ℝ)) ≤ W₂ f x t ∧ W₂ f x t ≤ C*(n:ℝ)^(-(1/6:ℝ))
  speeds : ∀ t ∈ Icc 0 T, ∀ i, ‖(motion x t i).2‖ ≤ C
  separation : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → c/n ≤ ‖(motion x t i).1 - (motion x t j).1‖
  energy : bulkSupOn (energyErrors f x) T ≤ (n:ℝ)^(-(1/2:ℝ)+ε)
  energy_at : ∀ t ∈ Icc 0 T, energyErrors f x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)

lemma on_event (h : (ofSolution G).Valid P) (cons : ∀ t ∈ Icc 0 T, (ofSolution G).Φ t = Φ t)
    (np : 0 < n) (g : (ofSolution G).Good ε c C x) : OnEvent P.f Φ T ε c C x := by
  have d (t) (ht : t ∈ Icc 0 T) : energyErrors P.f x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε) :=
    (errors_eq h x ht).symm.le.trans (g.energy t ht)
  refine ⟨solvesA (by exact_mod_cast np) g.init,?_,?_,?_,?_,Energy.sup_le G.origin.2 d,d⟩
  · rw [← squared_eq x cons]
    exact g.mean
  · intro t ht
    rw [← (actual_cost h np x ht).2]
    exact g.wasserstein t ht
  · intro t ht i
    rw [forward x ht.1]
    exact g.speed ht i
  intro t ht i j ne
  rw [forward x ht.1]
  exact g.apart t ht i j ne

/-- Quantifier order in the main theorem. The same c, C and d apply to
all particle numbers, all times and every admissible marginal size. -/
def RatesOn (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ)
    (Φ : ℝ → PhasePoint → PhasePoint) (T ε : ℝ) :=
  ∃ d c C : ℝ, 0 < d ∧ 0 < c ∧ 0 < C ∧
    (∀ n : ℕ, 0 < n → ∃ E : Set (State n), MeasurableSet E ∧
      1-C*(n:ℝ)^(-d) ≤ (iid f₀ n).real E ∧ ∀ x ∈ E, OnEvent f Φ T ε c C x) ∧
    (∀ n k : ℕ, 1 ≤ k → ∀ kn : k ≤ n,
      bulkSupOn (variation f₀ f kn) T ≤
        C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2)))

theorem rates (h : (ofSolution G).Valid P) (e : P.f 0 = f₀)
    (cons : ∀ t ∈ Icc 0 T, (ofSolution G).Φ t = Φ t) (q : (ofSolution G).Outcome ε) :
    RatesOn f₀ P.f Φ T ε := by
  obtain ⟨c,C,d,cp,Cp,dp,b,tv⟩ := q.rates
  refine ⟨d,c,C,dp,cp,Cp,?_,?_⟩
  · intro n np
    obtain ⟨E,m,l,v⟩ := b n np
    rw [sample_eq h G.origin.2 e] at l
    exact ⟨E,m,l,fun x hx => on_event h cons np (v x hx)⟩
  intro n k kp kn
  have np : 0 < n := kp.trans kn
  rw [← same_sup (g:=(ofSolution G).distance kn) (fun _ ht => variation_eq h e np kn ht)]
  exact tv.supremum G.origin.2 kp kn

end
end CoulombR3.Section4.Main
