import CoulombR12.CycleMotion.Product
import CoulombR12.CycleMotion.Change
import CoulombR12.CycleIntegral.Forced
import CoulombR3.Section3.SpreadPhase

/-! Separate the phase weights of retained trees and their fundamental circuit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrim
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion
open Spread (Loop atom atom_m skim skim_m trim roundTrip Layout liftOut)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T C Q : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {K : Set PhasePoint} {c : Loop V}

def within (V : Type) (K : Set PhasePoint) := Set.pi univ fun _ : V => K

lemma within_m (m : MeasurableSet K) : MeasurableSet (within V K) :=
  MeasurableSet.univ_pi fun _ => m

def phase (F : FlowData a T) (H : V → Force T) (r : V → V)
    (K : Set PhasePoint) (p q τ : V → ℝ) (P : V → PhasePoint) :=
  (within V K).indicator (fun Y => ∏ i, atom 1 (p i) (q i) (diff F H r τ Y i)) P

lemma phase_m (F : FlowData a T) (H : V → Force T) (r : V → V)
    (m : MeasurableSet K) (p q : V → ℝ) :
    Measurable (uncurry (phase F H r K p q)) := by
  have h := Finset.measurable_prod Finset.univ (fun i _ =>
    (atom_m 1 (p i) (q i)).comp ((measurable_pi_apply i).comp (diff_m F H r)))
  exact h.indicator ((within_m m).preimage measurable_snd)

def rim (c : Loop V) (F : FlowData a T) (H : V → Force T) (K : Set PhasePoint)
    (p q : V → ℝ) :=
  phase F (fun i : c.rim => H i) c.circ.pred K (skim c.rim p) (skim c.rim q)

lemma rim_m (m : MeasurableSet K) : Measurable (uncurry (rim c F H K p q)) :=
  phase_m _ _ _ m _ _

lemma atom_mass {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : q ≤ Q) :
    ∫⁻ z, atom 1 p q z ≤ ENNReal.ofReal (Q^2 * unitBallVolumeR3^2) := by
  unfold atom
  rw [lintegral_indicator_const box_m,one_mul,one_mul,box_eq hp.le hq.le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold content
  calc
    _ = q^2 * unitBallVolumeR3^2 := by field_simp
    _ ≤ _ := by gcongr

end
end CoulombR12.CycleTrim
