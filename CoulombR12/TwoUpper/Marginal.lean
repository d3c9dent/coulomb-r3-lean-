import CoulombR12.TwoUpper.Volume

/-! Domination after keeping the heavy edge and the two omitted chords on one stopped history. -/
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

namespace Block
variable (s : Block g H ν cal A D d m₀ Y M Q)

/-- Project after every admissible initialization has been tested. -/
def subset (h : History F w A n μ₁) (y : Config (Core r.q r.J)) (x₀ : PhasePoint)
    (v : TreeVolume.Times r.q) :=
  {z | Point h s.b cal d m₀ Y M Q y.1 x₀ v z ∧ (y,x₀) ∈ s.E ∧
    ∀ x, ‖x-x₀‖ ≤ rad n →
      ((y.1 g.slot,x),fixedJoint F cal Y g s.c (y.1 g.slot) x (tailPins g y.1) z) ∈ s.K}

variable (u₀ : TwoObserved.Range w F cal A Y m₀ n m) (card : Fintype.card r.J.verts ≤ m)
    (hp : 1 ≤ H)
include u₀ card hp

lemma realized (near : ‖x₁-x₀‖ ≤ rad n) :
    Realized h₁ (TwoWeights.edge h₁ r) (select s.c) s.b D
      ((TwoObserved.scene F cal Y g (y₁.1 g.slot) x₁).lines
        (planted F cal Y g (y₁.1 g.slot) x₁ (tailPins g y₁.1)))
      (tailPins g y₁.1) (s.subset h₁ y₁ x₀ v) (domain s.K (y₁.1 g.slot,x₁))
      (planted F cal Y g (y₁.1 g.slot) x₁ (tailPins g y₁.1)) := by
  rintro z ⟨p,_,l⟩
  unfold Point at p
  refine ⟨?_,code r,TwoObserved.actual h₁ r s.b.s,
    p.witness s.slice.link s.slice.paid u₀ card near hp,?_⟩
  · rw [s.slice.link]
    exact l x₁ near
  exact TwoObserved.actual_chords s.b.s s.c (by rw [s.slice.link];intro;rfl)

lemma project (b : Available F w A n) (near : ‖x₁-x₀‖ ≤ rad n) :
    Measure.pi (TwoWeights.ν h₁ r m₀) (s.subset h₁ y₁ x₀ v) ≤ s.fee (y₁.1,x₁) := by
  by_cases e : (s.subset h₁ y₁ x₀ v).Nonempty
  · have l := s.realized (h₁:=h₁) (y₁:=y₁) (v:=v) u₀ card hp near
    obtain ⟨z,p⟩ := e
    have a₁ := TwoObserved.High.source p.1
    let _ : ∀ j, IsProbabilityMeasure (TwoWeights.ν h₁ r m₀ j) := a₁.normalized
    exact l.project (a₁.chords (select s.c) (TwoWeights.select_mem s.c)) b
      (zero_le_one.trans hp) (s.slice.measurable (y₁.1 g.slot,x₁))
  rw [not_nonempty_iff_eq_empty.mp e,measure_empty]
  exact bot_le

end Block

end
end CoulombR12.TwoUpper
