import CoulombR3.Section4.MarginalVariation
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

lemma cond_tv [IsProbabilityMeasure μ] (hm : MeasurableSet H) (hp : μ H ≠ 0) :
    tv μ (ProbabilityTheory.cond μ H) ≤ μ.real Hᶜ := by
  have := cond_isProbabilityMeasure hp
  rw [probReal_compl_eq_one_sub hm,tv_swap]
  apply tv_lower _ measureReal_le_one
  intro A _
  rw [mul_comm,Measure.real,Measure.real,←ENNReal.toReal_mul,cond_mul_eq_inter hm]
  exact measureReal_mono inter_subset_right

lemma cond_mem (μ : Measure X) (hm : MeasurableSet H) :
    ∀ᵐ x ∂ProbabilityTheory.cond μ H, x ∈ H := by
  rw [ae_iff,cond_apply hm,show H ∩ {x | x ∉ H} = ∅ by ext;simp,measure_empty,mul_zero]

def Exchangeable (M : Measure (State n)) :=
  ∀ e : Perm n, MeasurePreserving (relabel e) M M

lemma exchange_samples (B : ExtendedBackground) (n : ℕ) :
    Exchangeable (samples B (Fin n)) := samples_preserve B

lemma Exchangeable.cond (h : Exchangeable M) (hm : MeasurableSet E) (he : Symmetric E) :
    Exchangeable (ProbabilityTheory.cond M E) := by
  intro e
  have v := (h e).restrict_preimage hm
  rw [show relabel e ⁻¹' E = E by ext;exact he.iff _ _] at v
  refine ⟨relabel_m e,?_⟩
  rw [ProbabilityTheory.cond,Measure.map_smul _ v.measurable.aemeasurable,v.map_eq]

def evolve (M : Measure (State n)) (t : ℝ) := M.map (fun x => run x t)

lemma evolve_prob (np : 0 < (n:ℝ)) (ht : 0 ≤ t) [IsProbabilityMeasure M] :
    IsProbabilityMeasure (evolve M t) :=
  (Measure.isProbabilityMeasure_map_iff (run_meas np ht).aemeasurable).mpr inferInstance

lemma Exchangeable.evolve_at (h : Exchangeable M) (np : 0 < (n:ℝ))
    (hx : ∀ᵐ x ∂M, x ∈ safe 0) (ht : 0 ≤ t) : Exchangeable (evolve M t) := by
  intro e
  refine ⟨relabel_m e,?_⟩
  have a := h e
  unfold evolve
  rw [Measure.map_map a.measurable (run_meas np ht)]
  refine (Measure.map_congr (g:=(fun x => run x t) ∘ relabel e)
    (hx.mono fun _ hy => (relabel_run e np hy ht).symm)).trans ?_
  rw [←Measure.map_map (run_meas np ht) a.measurable,a.map_eq]

def conditioned (B : ExtendedBackground) (E : Set (State n)) (t : ℝ) :=
  evolve (ProbabilityTheory.cond (samples B (Fin n)) E) t

lemma conditioned_prob (np : 0 < (n:ℝ)) (ht : 0 ≤ t)
    (p : samples B (Fin n) E ≠ 0) : IsProbabilityMeasure (conditioned B E t) := by
  have := cond_isProbabilityMeasure p
  exact evolve_prob np ht

lemma exchange_event (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Exchangeable (conditioned B (event B C c ε n) t) :=
  ((exchange_samples B n).cond (event_m ..) (event_symm B C c ε n)).evolve_at np
    ((cond_mem _ (event_m ..)).mono fun _ hx => event_safe hx) ht

end
end CoulombR3.Section4.Marginal
