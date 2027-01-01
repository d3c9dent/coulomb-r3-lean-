import CoulombR12.TwoUpper.Borel
import CoulombR12.TwoUpper.Enumeration

/-! Free volume for the two components split at the retained heavy edge, without changing the physical field. -/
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

def price (F : FlowData a σ) (w : Coordinates.Range)
    (A : Graph.Settings) {U : Full n} {r : Route w U} (g : Mount r) :=
  cost F w A n (Fintype.card (Others g.slot)) μ₁

def bill (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H)) (cal : Calibration F.base) (A : Graph.Settings) (Y : ℝ)
    (K : Set (Base × Joint r.J.verts)) (u : Base) (v : Others g.slot → RoughPin) :=
  Paper.excess (deposit (b₁.ρ F w A n) v) (price F w A g *
    b₁.s.pair (test b₁ cal Y K u) (planted F cal Y g u.1 u.2 v) (clocks v))

def model (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H)) (cal : Calibration F.base) (Y : ℝ)
    (K : Set (Base × Joint r.J.verts)) (u : Base) :=
  highIntegral (graph (Seat.zero r) c) g.left g.right (test b₁ cal Y K u)

namespace Slice
variable (q : Slice b₁ cal A D d m₀ Y M Q K)
include q

lemma mass (u : Base) :
    (∫⁻ p, bill b₁ cal A Y K u p ∂Measure.pi (pinLaw (b₁.ρ F w A n))) ≤
      price F w A g * model b₁ cal Y K u :=
  left_volume g.toFrame b₁.s (continuous (F:=F) (cal:=cal) (Y:=Y) (g:=g) u)
    u.1 (ρ:=b₁.ρ F w A n) (fun i => b₁.measurable i) (fun i => b₁.finite i)
    (q.measurable u) (price F w A g) F

end Slice

end
end CoulombR12.TwoUpper
