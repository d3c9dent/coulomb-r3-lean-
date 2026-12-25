import CoulombR3.Section4.MarginalBlocks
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

open ProbabilityTheory
variable {M N : Measure (State n)} {H : Set X}

abbrev Flat (m k : ℕ) := (Fin m × Fin k) → PhasePoint

def flatten (x : Fin m → State k) : Flat m k := fun p => x p.1 p.2
def split (x : Flat m k) : Fin m → State k := fun j i => x (j,i)

lemma flatten_m (m k : ℕ) : Measurable (flatten (m:=m) (k:=k)) :=
  Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
lemma split_m (m k : ℕ) : Measurable (split (m:=m) (k:=k)) :=
  Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply (j,i)

lemma flat_law (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ] (m k : ℕ) :
    MeasurePreserving flatten (copies (copies ρ k) m) (Measure.pi fun _ => ρ) := by
  refine ⟨flatten_m ..,Eq.symm (Measure.pi_eq fun S hS => ?_)⟩
  rw [Measure.map_apply (flatten_m ..) (MeasurableSet.pi countable_univ (fun i _ => hS i))]
  have e : flatten ⁻¹' Set.pi univ S =
      Set.pi univ (fun j => Set.pi univ fun i => S (j,i)) := by
    ext x
    simp [Set.mem_pi,flatten]
  rw [e,copies,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun _ _ => Measure.pi_pi _ _)

lemma split_law (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ] (m k : ℕ) :
    MeasurePreserving split (Measure.pi fun _ => ρ) (copies (copies ρ k) m) := by
  refine ⟨split_m ..,?_⟩
  rw [←(flat_law ρ m k).map_eq,Measure.map_map (split_m ..) (flatten_m ..)]
  exact Measure.map_id

def group (e : Partition n k m) (x : State n) := fun j => block e j x

lemma group_preserve (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ] (e : Partition n k m) :
    MeasurePreserving (group e) (copies ρ n) (copies (copies ρ k) m) :=
  (split_law ρ m k).comp (select_preserve ρ e.injective)

lemma test_product (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ]
    (e : Partition n k m) {f : State k → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, ∏ j, f (block e j x) ∂copies ρ n) =
    (∫⁻ y, f y ∂copies ρ k)^m := by
  have h := group_preserve ρ e
  have a := h.lintegral_comp (measurable_tensor (fun _ => mf))
  have u := tensor (fun _ : Fin m => copies ρ k) (fun _ => f) (fun _ => mf)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at u
  exact a.trans u

end
end CoulombR3.Section4.Marginal
