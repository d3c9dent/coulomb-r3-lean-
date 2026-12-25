import CoulombR3.Section4.MarginalSite
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


lemma cost_m (B : ExtendedBackground) (kn : k ≤ n) (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Measurable (costAt B kn t) :=
  Finset.measurable_fun_sum Finset.univ fun i _ => site_m B np ht (Fin.castLE kn i)

lemma good_cost (G : Background.Solution a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (kn : k ≤ n) (ht : t ∈ Icc 0 T) :
    IntegrableOn (costAt G.extended kn t) (event G.extended C c ε n)
      (samples G.extended (Fin n)) ∧
    (∫ x in event G.extended C c ε n, costAt G.extended kn t x ∂samples G.extended (Fin n)) ≤
      k * scale n ε ^ 2 := by
  let B := G.extended
  have g := good_scores G np C c ε (Fin.castLE kn)
  have a := (ae_restrict_mem (μ:=samples B (Fin n)) (event_m B C c ε n)).mono fun x hx =>
    cost_le_score np kn ht hx
  have i : IntegrableOn (costAt B kn t) (event B C c ε n) (samples B (Fin n)) :=
    g.1.integrable.mono' (cost_m B kn np ht.1).aestronglyMeasurable
      (a.mono fun x b => (Real.norm_of_nonneg (jointSq_nn ..)).le.trans b)
  exact ⟨i,(integral_mono_ae i g.1 a).trans g.2⟩

lemma initial_int (B : ExtendedBackground) (n : ℕ) [NeZero n] :
    Integrable initial (samples B (Fin n)) := by
  simpa using (initial_moment B (p:=1) le_rfl (by norm_num) n).1

theorem bad_cost [NeZero n] (G : Background.Solution a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (kn : k ≤ n) (ht : t ∈ Icc 0 T) :
    IntegrableOn (costAt G.extended kn t) (event G.extended C c ε n)ᶜ
      (samples G.extended (Fin n)) ∧
    (∫ x in (event G.extended C c ε n)ᶜ, costAt G.extended kn t x ∂samples G.extended (Fin n)) ≤
      k * (siteCap G.extended * ∫ x in (event G.extended C c ε n)ᶜ,
        initial x ∂samples G.extended (Fin n)) := by
  let B := G.extended
  rw [←integral_const_mul]
  exact restricted_sum np (event_m B C c ε n).compl (event_symm B C c ε n).compl
    (site_cov B np ht.1) (fun i => (site_m B np ht.1 i).aemeasurable) (fun _ _ => sq_nn ..)
    ((initial_int B n).const_mul (siteCap B)).restrict
    (ae_restrict_of_ae ((in_region B n).mono (fun _ h => site_mean G np ht h))) (Fin.castLE kn)

end
end CoulombR3.Section4.Marginal
