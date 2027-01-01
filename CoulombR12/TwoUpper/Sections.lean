import CoulombR12.TwoUpper.Joint
import CoulombR12.TwoUpper.Laws

/-! Integrate the non-heavy slots at each fixed heavy pin and averaged initialization before taking bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoUpper
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}
variable {h₁ : History F w A n μ₁}
    {b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H)}
    {j : RoughPin} {p₁ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}
    {clock : (Core r.q r.J → RoughPin) → ℝ} {y₁ : Config (Core r.q r.J)}
set_option synthInstance.maxSize 900
open TwoObserved (Fixed rad scene planted fixedJoint)
open TwoIntegral (highIntegral)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set ((RoughPin × PhasePoint) × Joint r.J.verts)} {T : Set (Pins.Times n)} {m : ℕ}
    {u : RoughPin × PhasePoint} {E : Set (Config (Core r.q r.J) × PhasePoint)}

variable {ν : Core r.q r.J → Measure RoughPin}

def total (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H)) (cal : Calibration F.base) (Y : ℝ)
    (K : Set (Base × Joint r.J.verts)) :=
  ⨆ u, model b₁ cal Y K u

namespace Slice
variable (q : Slice b₁ cal A D d m₀ Y M Q K)
include q

lemma sections (l : Laws b₁ A D ν) (E : Set (Config (Core r.q r.J) × PhasePoint)) :
    AnchorVolume.Sections g.slot ν E (rad n) (1+Y)
      (AnchorVolume.width (B:=F.extended) cal Y*Q) (charge b₁ cal A Y K)
      (price F w A g * total b₁ cal Y K) := by
  intro j _ x _
  rw [l.rest]
  refine le_trans ?_ ((q.mass (j,x)).trans (mul_le_mul' le_rfl (le_iSup _ (j,x))))
  apply lintegral_mono
  intro p
  dsimp only [AnchorVolume.restricted]
  by_cases h : (merge g.slot j p,x) ∈ AnchorVolume.admits E (rad n)
  · rw [indicator_of_mem h, merge_charge]
  rw [indicator_of_notMem h]
  exact bot_le

end Slice

end
end CoulombR12.TwoUpper
