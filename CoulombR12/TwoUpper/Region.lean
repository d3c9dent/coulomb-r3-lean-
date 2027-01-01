import CoulombR12.TwoLower.Uniform
import CoulombR12.TwoSpread.Upper

/-! Borel transformed restriction with the heavy pin and initialization kept fixed. -/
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

abbrev Base := RoughPin × PhasePoint

def domain (K : Set (Base × Joint r.J.verts)) (u : Base) :=
  {p : Joint r.J.verts | (u,p) ∈ K}

def Admissible (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (A : Graph.Settings) (d m₀ Y M Q : ℝ) (u : Base)
    (l : Joint r.J.verts) :=
  ∃ (h : History F w A n μ₁) (p : Others g.slot → RoughPin)
    (x : PhasePoint) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ),
    TwoObserved.High h r g c b₁ cal d m₀ Y M Q u.1 p x v z ∧ ‖u.2-x‖ ≤ rad n ∧
    fixedJoint F cal Y g c u.1 u.2 p z = l

structure Slice (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (A : Graph.Settings) (D d m₀ Y M Q : ℝ)
    (K : Set (Base × Joint r.J.verts)) : Prop where
  link : b₁.s = aside g c
  paid : Fixed b₁ n μ₁ D
  borel_set : MeasurableSet K
  valid : ∀ u l, (u,l) ∈ K → Admissible b₁ cal A d m₀ Y M Q u l

def test (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (Y : ℝ) (K : Set (Base × Joint r.J.verts)) (u : Base) :=
  cell b₁.b (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
    (scene F cal Y g u.1 u.2).lines (domain K u)

namespace Slice
variable (q : Slice b₁ cal A D d m₀ Y M Q K)
include q

lemma measurable (u : Base) : Measurable (uncurry (test b₁ cal Y K u)) :=
  cell_m (ShortRank.Model.family _) ((measurable_const.prodMk measurable_id) q.borel_set)

lemma small (u : Base) : ∀ J τ, test b₁ cal Y K u J τ ≠ 0 →
    TwoCover.Small F (graph (Seat.zero r) c) (CoreGraph.outside (graph (Seat.zero r) c)
      (TwoIntegral.rest g.left g.right)) τ := by
  intro J τ l
  obtain ⟨_,p,_,_,z,e,_,t⟩ := q.valid u (J,τ) (cell_mem l)
  rw [←(show (fixedJoint F cal Y g c u.1 u.2 p z).2 = τ from congrArg Prod.snd t)]
  exact e.cover u.2

lemma admitted (m₁ : TwoObserved.Range w F cal A Y m₀ n m) (card : Fintype.card r.J.verts ≤ m)
    (hp : 1 ≤ H) (u : Base) :
    TwoIntegral.High F w A n (graph (Seat.zero r) c) g.left g.right M Q b₁.b
      (TwoObserved.cap F cal Y) (PinMoment.pin u.1.1) (g.fast u.1 u.2) (test b₁ cal Y K u) := by
  intro J τ l
  have a₀ := cell_mem l
  obtain ⟨h,p,x,v,z,e,d₀,t⟩ := q.valid u (J,τ) a₀
  refine ⟨(cell_on a₀).le,h,code r,?_,e.band.heavy⟩
  rw [←(show (fixedJoint F cal Y g c u.1 u.2 p z).1 = J from congrArg Prod.fst t),
    ←(show (fixedJoint F cal Y g c u.1 u.2 p z).2 = τ from congrArg Prod.snd t)]
  exact e.support q.link q.paid m₁ card d₀ hp

end Slice

end
end CoulombR12.TwoUpper
