import CoulombR12.IndividualDetails.Signal
import CoulombR12.ForceWindow.Full

/-! On the same measurable event, all admissible prefixes satisfy the individual estimate and all isolated pairs have a pulse with common constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.IndividualDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages
variable {N k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {T Tbar A₀ L Θ R ℓ H M A β W γ ε s t : ℝ} {I : Set ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {D C U z L₁ L₂ : ℝ}

open PulseDetails

theorem all_pairs (B : VlasovBackground) (β : ℝ) (bp : 0 < β) :
    ∃ (ε : ℝ) (a : Constants B.T), 0 < ε ∧ a.lag = cell B.T B.L0 ∧
    ∀ Cstar : ℝ, 0 < Cstar → ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, β < γ → γ < 1/20 → ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ 1 →
      ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω),
      ∃ E : Set Ω, MeasurableSet E ∧ 1-Real.exp (-(N:ℝ)^γ) ≤ S.P.real E ∧
      ∀ ω ∈ E, (∀ i j, i ≠ j → (1:ℝ)/N ≤ ‖(S.Z i ω).1-(S.Z j ω).1‖) →
      ∀ s : ℝ, ∀ P : GroupSystem N, IsPhysicalSystem B S ω s P →
        bulkTreeCondition P B.T A₀ (bulkK0 β) →
        bulkArmCondition P B.T A₀ ⌊probeLog N⌋₊ Cstar →
        ∀ e : LocalEdge P,
          (∀ Tbar : ℝ, 0 < Tbar →
            Individual.signal B e P.t₁ ≤ C*Real.log N *
              ((N:ℝ)^(-(1/2:ℝ)+γ)*Real.exp (B.T/probeH N) + adjacentRoot e B.T Tbar A₀)) ∧
          (Individual.Isolated B e ε → ∃ F : Profile P e.left e.right, Pulse a F) := by
  obtain ⟨ε,a,ep,gap,realize⟩ := lemma_pulse.{u} B β
  obtain ⟨_,_,_,_,_,_,q⟩ := ForceWindow.proposition_bulk_windows.{u} B β bp
  refine ⟨ε,a,ep,gap,?_⟩
  intro Cstar cp
  obtain ⟨D,dp,h⟩ := q Cstar cp
  refine ⟨price B β D,price_pos B β dp,?_⟩
  intro γ bg gu A₀ ap au
  filter_upwards [h γ bg gu,eventually_ge_atTop 3] with N event hn
  intro Ω _ S
  obtain ⟨_,E,mass,prob,good⟩ := event S
  refine ⟨E,mass,prob,?_⟩
  intro ω hw space s P sys tree arm e
  obtain ⟨comp,groups,r,_⟩ := (good ω hw).2.2 space A₀ ap au s P sys tree arm
  refine ⟨fun _ tp => ?_,realize hn sys _ groups e⟩
  exact both (γ:=γ) hn sys ap au tp dp comp groups
    (fun i A ok => r i A ok.1 ok.2.1 ok.2.2) e

end
end CoulombR12.IndividualDetails
