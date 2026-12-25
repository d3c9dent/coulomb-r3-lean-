import CoulombR3.Section4.MarginalReverse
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

def forward (t : ℝ) (E : Set (State n)) := (fun x => run x t) '' E

def density (B : ExtendedBackground) (E : Set (State n)) (t : ℝ) (y : State n) :=
  (samples B (Fin n) E)⁻¹ * productWeight (B.f t) (recovered B t y)

lemma density_m (np : 0 < (n:ℝ)) (ht : 0 ≤ t) :
    Measurable (density B E t) :=
  measurable_const.mul ((weight_m (B.hf_meas t) n).comp (recovered_m B np ht))

lemma forward_inter (t : ℝ) (E F : Set (State n)) :
    F ∩ forward t E = forward t (E ∩ (fun x => run x t) ⁻¹' F) := by
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  rintro ⟨x,⟨hx,h⟩,rfl⟩
  exact ⟨h,x,hx,rfl⟩

lemma samples_density (B : ExtendedBackground) (n : ℕ) :
    samples B (Fin n) = volume.withDensity (productWeight (B.f 0)) :=
  product_density (B.hf_meas 0) n

/-- The density on the image is evaluated on the characteristics from
the recovered initial configuration. -/
theorem conditioned_density (G : Background.Solution a T)
    (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T) (s : E ⊆ safe 0) (m : MeasurableSet E) :
    conditioned G.extended E t =
      (volume.restrict (forward t E)).withDensity (density G.extended E t) := by
  ext F mf
  have k := m.inter (mf.preimage (run_meas np ht.1))
  rw [conditioned,evolve,Measure.map_apply (run_meas np ht.1) mf,
    ProbabilityTheory.cond_apply m,withDensity_apply _ mf,Measure.restrict_restrict mf,
    forward_inter,forward,Orbit.transport np ht.1 (inter_subset_left.trans s) k]
  simp only [density,weight_run G np ht]
  rw [lintegral_const_mul _ (weight_m (G.extended.hf_meas 0) n),samples_density,withDensity_apply _ k]

end
end CoulombR3.Section4.Marginal
