import CoulombR12.TwoLower.Region

/-! A single Borel function dominates the omitted-time probability and pays the free-volume integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLower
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
variable {h₀ : History F w A n μ₀} {p₀ : Seat r}
    {b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)}
    {y₀ : Config (Core r.q r.J)}
open TwoObserved (joint Low Fixed)
open TwoIntegral (lowIntegral delay)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set (Joint r.J.verts)} {T : Set (Pins.Times n)}

def bill (b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H))
    (A : Graph.Settings) (K : Set (Joint r.J.verts)) :=
  Paper.wholeTest (actualLayout p₀) b₀.s (b₀.ρ F w A n)
    (cost F w A n (Fintype.card (Core r.q r.J)) μ₀)
    (Monitor.clock F) F.field (test b₀ K)

def subset (h : History F w A n μ₀)
    (b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H))
    (cal : Calibration F.base) (d M R ℓ : ℝ) (K : Set (Joint r.J.verts))
    (y₀ : Config (Core r.q r.J)) (v : TreeVolume.Times r.q) :=
  {z | Low h r p₀ c b₀ cal d M R ℓ y₀ v z ∧ joint F p₀ c y₀ z ∈ K}

namespace Slice
variable (q : Slice b₀ cal A D d M R ℓ K)
include q

lemma borel : Measurable (bill b₀ A K) :=
  Paper.wholeTest_m _ _ (fun i => b₀.measurable i) q.measurable

lemma volume :
    integrate (pinLaw (b₀.ρ F w A n)) (bill b₀ A K) ≤
      cost F w A n (Fintype.card (Core r.q r.J)) μ₀ * lowIntegral (graph p₀ c) (test b₀ K) :=
  TwoSpread.wholeCost _ _ (ShortTwo.preserves F)
    (fun i => b₀.measurable i) (fun i => b₀.finite i) q.measurable _

lemma realized :
    Realized h₀ (TwoWeights.edge h₀ r) (select c) b₀ D
      ((allFree F r.J.verts).lines (TwoObserved.free F p₀ y₀)) y₀.1
      (subset h₀ b₀ cal d M R ℓ K y₀ v) K (TwoObserved.free F p₀ y₀) := by
  rintro z ⟨l,m⟩
  refine ⟨?_,code r,TwoObserved.actual h₀ r b₀.s,l.witness q.link q.paid,?_⟩
  · rw [q.link]
    exact m
  exact TwoObserved.actual_chords b₀.s c (by rw [q.link];intro;rfl)

lemma bound (k₀ : Available F w A n) (hp : 0 ≤ H) :
    Measure.pi (TwoWeights.ν h₀ r M) (subset h₀ b₀ cal d M R ℓ K y₀ v) ≤
      bill b₀ A K y₀ := by
  by_cases e : (subset h₀ b₀ cal d M R ℓ K y₀ v).Nonempty
  · have g := q.realized (h₀:=h₀) (y₀:=y₀) (v:=v)
    obtain ⟨z,m⟩ := e
    have s := m.1.source
    let : ∀ j, IsProbabilityMeasure (TwoWeights.ν h₀ r M j) := s.normalized
    rw [bill,Paper.wholeTest,ite_eq_left (g.span ⟨z,m⟩)]
    exact g.project (s.chords (select c) (TwoWeights.select_mem c)) k₀ hp q.measurable
  rw [not_nonempty_iff_eq_empty.mp e,measure_empty]
  exact bot_le

end Slice

end
end CoulombR12.TwoLower
