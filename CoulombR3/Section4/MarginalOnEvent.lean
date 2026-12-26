import CoulombR3.Section4.MarginalEvent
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


variable (np : 0 < (n:ℝ)) (h : x ∈ event B C c ε n)
include np h

lemma event_true :
    ∃ (P : GroupSystem n) (e : Perm n), Physical P ∧ P.t₁ = B.T ∧
      (∀ t ∈ Icc 0 B.T, run x t = relabel e (history P t)) ∧
      ∀ i, bulkTrueBounds P B.T (e i) C := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  obtain ⟨P,q,v⟩ := g.full
  have w : Physical P := ⟨q.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.1,
    q.2.2.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.2.2.2.1⟩
  exact ⟨P,e,w,q.finish,fun _ ht => (relabel_run e np g.init ht.1).trans
    (congrArg (relabel e) (Rates.realized q ht)),fun i => v _⟩

lemma event_phase (ht : t ∈ Icc 0 B.T) (i : Fin n) :
    ‖run x t i‖ ≤ C := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  rw [relabel_run e np g.init ht.1]
  exact g.phase t ht (e i)

lemma event_strong : (∑ i, Rates.error B x i ^ 2) / n ≤ (n:ℝ)^(-1+ε) := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  simp_rw [relabel_error e np g.init]
  rw [Equiv.sum_comp e (fun i => Rates.error B y i ^ 2)]
  exact g.strong

lemma event_label (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    labelDist B x i t ≤ Rates.error B x i := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  rw [labelDist,relabel_run e np g.init ht.1,relabel_error e np g.init]
  exact label_le g (e i) ht

lemma event_average : (∑ i, labelSup B x i) / n ≤ (n:ℝ)^(-1+ε) := by
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  simp_rw [relabel_label e np g.init]
  rw [Equiv.sum_comp e (labelSup B y)]
  exact label_mean g

lemma event_pair (ht : t ∈ Icc 0 B.T) (i : Fin n) :
    ‖B.Φ t (x i) - run x t i‖ ≤ Rates.error B x i := by
  rw [norm_sub_rev,Prod.norm_def]
  apply le_trans _ (event_label np h i ht)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end
end CoulombR3.Section4.Marginal
