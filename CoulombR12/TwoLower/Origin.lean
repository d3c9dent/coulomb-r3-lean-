import CoulombR12.TwoLower.Sum

/-! The local data give a common witness using only the estimated comparison error. -/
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

variable {ρ : Core r.q r.J → RoughPin → ℝ≥0∞} {Ω : Type} [Fintype Ω] {ε : ℝ}
    {s : Ω → Block p₀ H ρ cal A D d M R ℓ}

/-- Data visible before taking the time marginal. In particular there is
no bound on either the omitted-time probability or the model integral. -/
structure Input (h : History F w A n μ₀) (s : Block p₀ H ρ cal A D d M R ℓ)
    (y : Config (Core r.q r.J)) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) : Prop where
  data : TwoObserved.Data h r s.b (Specification.stitch r.q (v,z)) y.1
  clock : ∀ i, clocks y.1 i = v i.val
  short : ∀ i, spread r (Specification.stitch r.q (v,z)) (tips (s.c i)) ≤ TwoCover.radius F
  kept : joint F p₀ s.c y z ∈ s.K

structure Sizes (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n k : ℕ) (D H R : ℝ) : Prop where
  ready : Available F w A n
  motion : TwoMotion.Range F w A n
  small : D ≤ μ₀
  room : TwoMotion.H₀ F w k ≤ H
  cap : H + spanR F.base w.β ≤ R

lemma Sizes.hp (m : Sizes F w A n k D H R) : 0 ≤ H :=
  (zero_le_one.trans (TwoMotion.H₀_ge ..)).trans m.room

theorem sizes (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (sup : cal.Supply.{0} w.β)
    (small : w.γ < μ₀/2) (delta : w.δ' ≤ w.p.deltaStar)
    (ds : D ≤ μ₀) (room : TwoMotion.H₀ F w k ≤ H)
    (cap : H + spanR F.base w.β ≤ R) : ∀ᶠ n in atTop, Sizes F w A n k D H R := by
  filter_upwards [TwoFee.available F w A cal sup A.tp,
    TwoMotion.range F w A small delta] with n b u
  exact ⟨b,u,ds,room,cap⟩

structure Origin (h : History F w A n μ₀) (r : Route w U) (p₀ : Seat r)
    (cal : Calibration F.base) (D d M : ℝ) (y : Config (Core r.q r.J)) : Prop where
  source : Source h r cal d M
  host : h.G = Seeds.graphOf r
  low : h.o = none
  pinned : TwoMotion.Pinned h p₀ y D

lemma Origin.witness (m : Sizes F w A n k D H R)
    (card : Fintype.card r.J.verts ≤ k) (o : Origin h₀ r p₀ cal D d M y₀)
    {b : Block p₀ H ρ cal A D d M R ℓ}
    (l : ℓ ≤ TwoLayout.width b.c (Specification.stitch r.q (v,z))) (q : Input h₀ b y₀ v z) :
    z ∈ subset h₀ b.b cal d M R ℓ b.K y₀ v :=
  ⟨⟨o.source,o.host,o.low,q.clock,q.data,
    TwoMotion.trace m.motion o.host o.low o.pinned m.small card m.room,
    TwoMotion.enclosure m.motion o.host o.low o.pinned m.small card m.room m.hp m.cap,l,q.short⟩,q.kept⟩

end
end CoulombR12.TwoLower
