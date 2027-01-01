import CoulombR12.PulseDetails.Pulse

/-! Lemma l:pulse. The constants and short cells precede every sample, graph, edge and stopping time. The pulse itself quantifies over all positive A₀ and Tbar. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PulseDetails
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

theorem lemma_pulse (B : VlasovBackground) (β : ℝ) :
    ∃ (ε : ℝ) (a : Constants B.T), 0 < ε ∧ a.lag = cell B.T B.L0 ∧
    ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
      3 ≤ N → IsPhysicalSystem B S ω s P →
      ∀ G : SimpleGraph (Fin N),
      (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
        FormsBulkTestGroupOn B P s (bulkKStar β) U) →
      ∀ e : LocalEdge P, Individual.Isolated B e ε →
      ∃ F : Profile P e.left e.right, Pulse a F := by
  obtain ⟨ε,c,C,q,Θ,H,ep,cp,Cp,one,tp,hp,pairs⟩ := localProfiles_of_bulk B β
  obtain ⟨lp,u,_⟩ := cell_spec B.hT B.hL0
  let a : Constants B.T := ⟨c,C,q,Θ,H,cell B.T B.L0,B.hT,cp,Cp,one,tp,hp,lp,u⟩
  refine ⟨ε,a,ep,rfl,?_⟩
  intro N Ω _ S ω s P hn sys G groups e iso
  obtain ⟨F,v,f,g,k,l,r,y,z⟩ := pairs sys groups e (Individual.relative sys iso)
  have ok : Fits a F := ⟨f,g,k,l,r,y,z⟩
  have n : 3 ≤ P.N := by rw [sys.2.2.2.2.1]; exact_mod_cast hn
  exact ⟨F,combine ok n v⟩

end
end CoulombR12.PulseDetails
