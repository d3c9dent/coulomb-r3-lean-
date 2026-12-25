import CoulombR3.Section4.UnitsSuccess
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


def combined (F : Evolution T) (x : State n) (t : ℝ) :=
  F.observed x t ^ 2 + F.errors x t

lemma combined_nn (F : Evolution T) (x : State n) (t : ℝ) : 0 ≤ combined F x t :=
  add_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma confined_law (v : F.Valid P) (ht : t ∈ Icc 0 T) :
    confined (F.law t) P.c₀ := by
  have m : MeasurableSet {z : PhasePoint | ‖z‖ ≤ P.c₀} :=
    measurableSet_le measurable_norm measurable_const
  rw [confined,law,v.fit t ht,ae_iff]
  change phaseDensity (P.f t) {z : PhasePoint | ‖z‖ ≤ P.c₀}ᶜ = 0
  rw [phaseDensity,withDensity_apply _ m.compl]
  refine setLIntegral_eq_zero m.compl ?_
  intro z hz
  have e : P.f t z = 0 := by_contra fun ne => hz (P.jet.supp t ht z ne)
  simp [e]

lemma combined_cont [NeZero n] {A : Set (State n)} (np : 0 < (n:ℝ))
    (v : F.Valid P) (s : ∀ x ∈ A, x ∈ safe 0) (ht : t ∈ Icc 0 T) :
    Continuous (fun x : A => combined F x.val t) := by
  have := law_prob v ht
  have f := Energy.fixed_on np s ht.1
  have p : Continuous (fun x : A => Energy.pot (run x.val t)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Energy.pot_c (safe_run np (s _ x.property) ht.1)).comp_of_eq f.continuousAt rfl
  have w : Continuous (fun x : A => F.observed x.val t ^ 2) :=
    ((assign_cont (n:=n) (confined_law v ht)).comp f).congr fun x =>
      (empirical_eq (inj_safe (safe_run np (s _ x.property) ht.1)) _).symm
  exact w.add ((((Energy.kin_c n).comp f).sub continuous_const).abs.add (p.sub continuous_const).abs)

def Regular (F : Evolution T) (n : ℕ) :=
  ∃ E : Set (State n), MeasurableSet E ∧ (∀ᵐ x ∂F.ensemble n, x ∈ E) ∧
    ∀ x ∈ E, x ∈ safe 0 ∧ BddAbove (combined F x '' Icc 0 T)

lemma of_solution_regular (G : Solution a T) (np : 0 < (n:ℝ)) :
    Regular (ofSolution G) n := by
  have : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast np)⟩
  exact ⟨Energy.region G.extended n, Energy.region_meas _ _, Energy.in_region _ _,
    fun x hx => ⟨hx.1,Energy.combined_bdd G np hx⟩⟩

lemma peak_meas (v : F.Valid P) (np : 0 < (n:ℝ)) (p : Regular F n) :
    AEMeasurable F.peak (F.ensemble n) := by
  have : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast np)⟩
  obtain ⟨E,m,a,w⟩ := p
  rw [← Measure.restrict_eq_self_of_ae_mem a]
  apply aemeasurable_restrict_of_measurable_subtype m
  exact Energy.sup_meas (F:=fun x : E => combined F x.val) (T:=T)
    (fun _ ht => combined_cont np v (fun x hx => (w _ hx).1) ht)
    (fun x => (w _ x.property).2)

end
end CoulombR3.Section4.Units
