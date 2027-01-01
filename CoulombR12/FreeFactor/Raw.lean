import CoulombR12.TwoPowers.Tree
import CoulombR12.TwoImages.Centers

/-! The raw small-span low-weight observation before projection and change of variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeFactor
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
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
open TwoScales (Index Table form Before TreeBins treeRate)
open TwoLower (Origin Sizes)
open TwoWeights (amount event localFactor)
open TwoImages (Retained)
set_option synthInstance.maxSize 2500
variable {n k : ℕ} {a σ H D d M R ε : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₀}
    {U : Full n} {r : Route w U} {p₀ : Seat r} {c : Pick r}
    {a₀ : Index n (Core r.q r.J)} {r₀ : Core r.q r.J → Bool}
    {v : TreeVolume.Times r.q} {z : TwoWeights.omitted r → ℝ}
    {y₀ : Config (Core r.q r.J)} {T : Set (Pins.Times n)}
    {i : Table F r a₀ r₀ H μ₀ D}

/-- True inputs at fixed tree bins. These do not contain estimates on
the free trajectories, transformed densities or model integrals. -/
structure PinsAt (h : History F w A n μ₀) (p₀ : Seat r) (c : Pick r)
    (a₀ : Index n (Core r.q r.J)) (r₀ : Core r.q r.J → Bool)
    (y : Config (Core r.q r.J)) (v : TreeVolume.Times r.q)
    (z : TwoWeights.omitted r → ℝ) : Prop where
  clock : ∀ j, clocks y.1 j = v j.val
  pre : Before h r (positions p₀ c) (Specification.stitch r.q (v,z)) y.1 r₀
  tree : TreeBins h r (positions p₀ c) (Specification.stitch r.q (v,z)) a₀
  short : ∀ j, spread r (Specification.stitch r.q (v,z)) (tips (c j)) ≤ TwoCover.radius F

def Fits (h : History F w A n μ₀) (p₀ : Seat r) (i : Table F r a₀ r₀ H μ₀ D)
    (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) :=
  (form a₀ r₀ i.val).Accepts (spanR F.base w.β)
    (TwoObserved.phase h r (positions p₀ i.val.1) (Specification.stitch r.q (v,z)))

def lag (n : ℕ) (w : Coordinates.Range) (ε : ℝ) := TwoIntegral.delay n (3*w.g) ε

structure Point (h : History F w A n μ₀) (p₀ : Seat r) (cal : Calibration F.base)
    (d M ε : ℝ) (i : Table F r a₀ r₀ H μ₀ D) (y : Config (Core r.q r.J))
    (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) : Prop where
  origin : Origin h r p₀ cal D d M y
  pins : PinsAt h p₀ i.val.1 a₀ r₀ y v z
  fits : Fits h p₀ i v z
  gap : lag n w ε ≤ TwoLayout.width i.val.1 (Specification.stitch r.q (v,z))

def deck (p₀ : Seat r) (i : Table F r a₀ r₀ H μ₀ D) (hp : 0 ≤ H) :=
  i.property.deck (positions p₀ i.val.1) (gate_one F w hp)

lemma Point.observed (m : Sizes F w A n k D H R) (card : Fintype.card r.J.verts ≤ k)
    (b : Point h p₀ cal d M ε i y₀ v z) :
    TwoObserved.Low h r p₀ i.val.1 (deck p₀ i m.hp) cal d M R (lag n w ε) y₀ v z := by
  have o := b.origin
  exact ⟨o.source,o.host,o.low,b.pins.clock,b.pins.pre.data b.fits i.property m.hp,
    TwoMotion.trace m.motion o.host o.low o.pinned m.small card m.room,
    TwoMotion.enclosure m.motion o.host o.low o.pinned m.small card m.room m.hp m.cap,
    b.gap,b.pins.short⟩

end
end CoulombR12.FreeFactor
