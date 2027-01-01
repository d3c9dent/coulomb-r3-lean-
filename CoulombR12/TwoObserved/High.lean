import CoulombR12.TwoObserved.Frame

/-! The heavy calculation works for all admissible pair initializations on the same observed history. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoObserved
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
variable {m : ℕ}
    (q : High h₁ r g c b₁ cal d m₀ Y M Q j p₁ x₀ v z)
    (link : b₁.s = aside g c) (paid : Fixed b₁ n μ₁ R)
    (u : Range w F cal A Y m₀ n m) (card : Fintype.card r.J.verts ≤ m)
    (near : ‖x₁-x₀‖ ≤ rad n) (hp : 1 ≤ H)

def fixedJoint (F : FlowData a σ) (cal : Calibration F.base) (Y : ℝ)
    (g : Mount r) (c : Pick r) (j : RoughPin) (x₁ : PhasePoint)
    (p : Others g.slot → RoughPin) (z : TwoWeights.omitted r → ℝ) : Joint r.J.verts :=
  (planted F cal Y g j x₁ p,(aside g c).allTimes (clocks p) (chosen c z))

namespace High
include q

lemma cover (x₁ : PhasePoint) :
    TwoCover.Small F (graph (Seat.zero r) c)
      (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (fixedJoint F cal Y g c j x₁ p₁ z).2 :=
  (q.data.small c q.short).high g q.clock

lemma anchor_time :
    localTime r (Specification.stitch r.q (v,z)) s(g.left,g.right) = j.1 :=
  (TwoLayout.anchor_time g z v).trans q.held.symm

include link
lemma timed : ∀ i, date r b₁.s (Specification.stitch r.q (v,z)) i =
    Sum.elim (clocks p₁) (chosen c z) i := by
  rw [link]
  exact TwoLayout.times_aside g c z v q.clock

include paid u card hp near

lemma witness :
    TwoSheet.Witness h₁ b₁ R (code r)
      ((scene F cal Y g j x₁).lines (planted F cal Y g j x₁ p₁))
      p₁ (chosen c z) (actual h₁ r b₁.s) := by
  apply q.data.witness q.source paid
    (CoreGraph.outside_le.trans (TwoLayout.original (Seat.zero r) c)) q.host
    (by rw [link];exact q.band.off) (q.timed link)
    (tracks u card q.center near hp)
  intro i
  have b := (b₁.ends (.inl i)).symm
  rw [link,TwoLayout.aside_tree] at b
  exact TwoLayout.high_read F n (cap F cal Y) (PinMoment.pin j.1) (g.fast j x₁)
    g.toFrame j p₁ i b

lemma support :
    Supported h₁ b₁.b (CoreGraph.outside (graph (Seat.zero r) c)
      (TwoIntegral.rest g.left g.right)) (code r)
      ((scene F cal Y g j x₁).lines (fixedJoint F cal Y g c j x₁ p₁ z).1)
      (fixedJoint F cal Y g c j x₁ p₁ z).2 := by
  have b := (q.witness link paid u card near hp).supported (zero_le_one.trans hp)
  rw [link] at b
  exact b

end High

end
end CoulombR12.TwoObserved
