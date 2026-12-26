import CoulombR3.Section4.MarginalEquivariance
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


def Symmetric (E : Set (State n)) := ∀ e : Perm n, ∀ x ∈ E, relabel e x ∈ E

def hull (E : Set (State n)) := ⋃ e : Perm n, relabel e ⁻¹' E

lemma hull_m (m : MeasurableSet E) : MeasurableSet (hull E) :=
  MeasurableSet.iUnion fun e => m.preimage (relabel_m e)

lemma subset_hull (E : Set (State n)) : E ⊆ hull E :=
  fun _ h => mem_iUnion.mpr ⟨Equiv.refl _,h⟩

lemma hull_symm (E : Set (State n)) : Symmetric (hull E) := by
  intro e x hx
  obtain ⟨f,hf⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨f.trans e.symm,by
    change relabel (f.trans e.symm) (relabel e x) ∈ E
    have q : relabel (f.trans e.symm) (relabel e x) = relabel f x := by
      funext i; simp [relabel]
    exact q ▸ (show relabel f x ∈ E from hf)⟩

lemma Symmetric.iff (a : Symmetric E) (e : Perm n) (x : State n) :
    relabel e x ∈ E ↔ x ∈ E := by
  refine ⟨fun hx => ?_,a e x⟩
  have h := a e.symm _ hx
  rw [show relabel e.symm (relabel e x) = x from by funext i;simp [relabel] ] at h
  exact h

def event (B : ExtendedBackground) (C c ε : ℝ) (n : ℕ) :=
  hull (High.domain B (fun _ x => Rates.Good B C c ε x ∧ inside B x) n)

lemma event_m (B : ExtendedBackground) (C c ε : ℝ) (n : ℕ) : MeasurableSet (event B C c ε n) :=
  hull_m High.dom_meas

lemma event_symm (B : ExtendedBackground) (C c ε : ℝ) (n : ℕ) :
    Symmetric (event B C c ε n) := hull_symm _

lemma event_high (h : High B (fun _ => Rates.Good B C c ε)) :
    High B (fun n x => x ∈ event B C c ε n) :=
  (h.both (inside_high B)).full.mono (Eventually.of_forall fun _ _ hx => subset_hull _ hx)

lemma decode (h : x ∈ event B C c ε n) :
    ∃ (e : Perm n) (y : State n), Rates.Good B C c ε y ∧ inside B y ∧ x = relabel e y := by
  obtain ⟨e,he⟩ := mem_iUnion.mp h
  change relabel e x ∈ High.domain B (fun _ u => Rates.Good B C c ε u ∧ inside B u) n at he
  have a : Rates.Good B C c ε (relabel e x) ∧ inside B (relabel e x) := High.valid he
  exact ⟨e.symm,relabel e x,a.1,a.2,by funext i;simp [relabel]⟩

lemma event_safe : event B C c ε n ⊆ safe 0 := by
  intro x h
  obtain ⟨e,y,g,_,rfl⟩ := decode h
  exact relabel_safe e g.init

lemma event_inside (h : x ∈ event B C c ε n) : inside B x := by
  obtain ⟨e,y,_,v,rfl⟩ := decode h
  exact fun i => v (e i)

end
end CoulombR3.Section4.Marginal
