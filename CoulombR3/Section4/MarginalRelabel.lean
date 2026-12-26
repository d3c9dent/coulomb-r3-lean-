import CoulombR3.Section4.EnergyLimits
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


abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def relabel (e : Perm n) (x : Fin n → X) : Fin n → X := fun i => x (e i)

lemma relabel_m (e : Perm n) : Measurable (relabel (X:=X) e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

lemma relabel_preserve (μ : Measure X) [IsProbabilityMeasure μ] (e : Perm n) :
    MeasurePreserving (relabel e) (copies μ n) (copies μ n) := by
  let u := MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) e.symm
  have h : MeasurePreserving u (copies μ n) (copies μ n) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => μ) e.symm
  have a : relabel e = u := by
    funext x i
    have l := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => X) e.symm x (e i)
    rw [e.symm_apply_apply] at l
    exact l.symm
  rwa [a]

lemma samples_preserve (B : ExtendedBackground) (e : Perm n) :
    MeasurePreserving (relabel e) (samples B (Fin n)) (samples B (Fin n)) := by
  have := prob (origin B)
  exact relabel_preserve (Energy.law B 0) e

lemma relabel_safe (e : Perm n) (h : x ∈ safe 0) : relabel e x ∈ safe 0 :=
  fun i j ne => h (e i) (e j) (e.injective.ne ne)

lemma relabel_rhs (e : Perm n) (x : State n) : rhs (relabel e x) = relabel e (rhs x) := by
  funext i
  refine Prod.ext rfl ?_
  exact congrArg ((n:ℝ)⁻¹ • ·) (Equiv.sum_comp e (fun j => coulombK (diff x (e i) j)))

lemma relabel_ode (e : Perm n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) (ht : 0 ≤ t) :
    relabel e (run x t) - relabel e x = ∫ u in (0:ℝ)..t, rhs (relabel e (run x u)) := by
  let L : State n →L[ℝ] State n :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  have int := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) ht
    ((run_spec np h).2.2.1.mono Icc_subset_Ici_self)
  have a := congrArg L (equation np h ht)
  rw [←L.intervalIntegral_comp_comm int] at a
  simp_rw [relabel_rhs]
  exact a

end
end CoulombR3.Section4.Marginal
