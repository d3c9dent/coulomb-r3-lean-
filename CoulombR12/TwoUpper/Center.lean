import CoulombR12.TwoUpper.Sections
import CoulombR12.AnchorVolume.Ordinary

/-! Retain both the old root and the true center for the heavy initialization ball. -/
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
    {C : ℝ≥0∞} {p₂ : Core r.q r.J → RoughPin}

def tailPins (g : Mount r) (p : Core r.q r.J → RoughPin) (j : Others g.slot) := p j.val

def Point (h₁ : History F w A n μ₁) (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (d m₀ Y M Q : ℝ) (p : Core r.q r.J → RoughPin)
    (x₀ : PhasePoint) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) :=
  TwoObserved.High h₁ r g c b₁ cal d m₀ Y M Q (p g.slot) (tailPins g p) x₀ v z

/-- The old root and the center of the new ball are retained together
for the average. The old root need not be a vertex of the heavy pair. -/
def Center (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (A : Graph.Settings) (d m₀ Y M Q : ℝ)
    (clock : (Core r.q r.J → RoughPin) → ℝ) (y : Config (Core r.q r.J)) (x : PhasePoint) :=
  ∃ (h : History F w A n μ₁) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ),
    Point h b₁ cal d m₀ Y M Q y.1 x v z ∧ clock y.1 ∈ Icc (-a) h.P.t₁ ∧
    ‖y.2-actual h.P (code r g.layout.root) (clock y.1)‖ ≤ rad n

lemma Center.witness (v : Center b₁ cal A d m₀ Y M Q clock y₁ x₀) :
    AnchorVolume.Witness (B:=F.extended) w cal A Y m₀ Q n g.toFrame clock y₁ x₀ := by
  obtain ⟨h,t,z,p,s,e⟩ := v
  have a₀ := TwoObserved.High.center p
  unfold tailPins at a₀
  rw [merge_all] at a₀
  obtain ⟨u,L,d',m',i,j,k,l,f,w',r'⟩ := a₀
  exact ⟨h.P,u,code r,L,d',m',i,j,k,l,f,w',r',s,e⟩

structure Block (g : Mount r) (H : ℝ) (ν : Core r.q r.J → Measure RoughPin)
    (cal : Calibration F.base) (A : Graph.Settings) (D d m₀ Y M Q : ℝ) where
  c : Pick r
  b : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
    (Others g.slot) (TwoFee.gate F w H)
  K : Set (Base × Joint r.J.verts)
  slice : Slice b cal A D d m₀ Y M Q K
  law : Laws b A D ν
  clock : (Core r.q r.J → RoughPin) → ℝ
  E : Set (Config (Core r.q r.J) × PhasePoint)
  compact : IsCompact E
  retained : ∀ y x, (y,x) ∈ E → Center b cal A d m₀ Y M Q clock y x

def prefactor (F : FlowData a σ) (w : Coordinates.Range)
    (A : Graph.Settings) {U : Full n} {r : Route w U} (g : Mount r) (C : ℝ≥0∞) (Q : ℝ) :=
  C * ENNReal.ofReal (Real.log n ^ 3) * ENNReal.ofReal (Q^2) * price F w A g

namespace Block
variable (s : Block g H ν cal A D d m₀ Y M Q)

def J := total s.b cal Y s.K
def fee := charge s.b cal A Y s.K

end Block

end
end CoulombR12.TwoUpper
