import CoulombR12.Convergence.Background

/-! Characteristics and density tied to an arbitrary closed classical interval. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

open CoulombR3.Section2.Background
open CoulombR3.Section4.MeanField (Evolution power_mono tv_mono)
open CoulombR12

namespace CoulombR3.Section4.MeanField.Evolution
variable {T : ℝ} (F : Evolution T)

structure Valid12 (P : Density T) : Prop where
  fit : ∀ t ∈ Icc 0 T, F.f t = P.f t
  start : ∀ z, F.Φ 0 z = z
  ode : ∀ t ∈ Icc 0 T, ∀ z,
    F.Φ t z = z + ∫ s in (0:ℝ)..t, ((F.Φ s z).2,selfField P.f s (F.Φ s z).1)
  volume : ∀ t ∈ Icc 0 T, MeasurePreserving (F.Φ t) MeasureTheory.volume MeasureTheory.volume
  transport : ∀ t ∈ Icc 0 T, MeasurePreserving (F.Φ t) (F.law 0) (F.law t)

end CoulombR3.Section4.MeanField.Evolution

namespace CoulombR12
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : IntervalBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {P : Density T} {G : FlowData a T}
    {ρ σ : Measure PhasePoint} {A M H : ℝ} {I : Picard.Initial}

def ofInterval (B : IntervalBackground)
    (h : Continuous (uncurry B.Φ)) : Evolution B.T := ⟨B.f,B.Φ,h⟩

def ofFlow (G : FlowData a T) : Evolution T := ofInterval G.extended G.joint

theorem ofFlow_valid (G : FlowData a T) (P : Density T)
    (f : P.f = G.f) (e : selfField P.f = G.E) : (ofFlow G).Valid12 P := by
  refine ⟨fun t ht => (G.f_eq ht).trans (congrFun f.symm t), G.base.Phi_zero,?_,
    fun t ht => G.preserves ht, fun t ht => ⟨G.extended.hΦ_meas t,G.extended.hΦ_transport t ht⟩⟩
  intro t ht z
  rw [e]
  exact G.eqn z ht

end CoulombR12
end
