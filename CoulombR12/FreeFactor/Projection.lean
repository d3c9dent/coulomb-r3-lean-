import CoulombR12.FreeFactor.Raw

/-! Construct the actual free integral by the injective Borel image of each original compact projection. -/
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

/-- Only physical observations and their assigned chord dates occur in
the compact restriction. The model phases have not yet been formed. -/
structure Restriction (p₀ : Seat r) (cal : Calibration F.base) (A : Graph.Settings)
    (a₀ : Index n (Core r.q r.J)) (r₀ : Core r.q r.J → Bool) (H D d M ε : ℝ) where
  keep : Table F r a₀ r₀ H μ₀ D → Set (Retained (Core r.q r.J))
  compact : ∀ i, IsCompact (keep i)
  valid : ∀ i x, x ∈ keep i →
    ∃ (h : History F w A n μ₀) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ),
      Point h p₀ cal d M ε i x.1 v z ∧ chosen i.val.1 z = x.2

namespace Restriction
variable (u : Restriction p₀ cal A a₀ r₀ H D d M ε)
    (m : Sizes F w A n k D H R) (card : Fintype.card r.J.verts ≤ k)

def image (i : Table F r a₀ r₀ H μ₀ D) :=
  TwoImages.take (actualLayout p₀) F (positions p₀ i.val.1) '' u.keep i

lemma borel : MeasurableSet (u.image i) := by
  apply TwoImages.image _ (u.compact i).measurableSet
  intro x l
  obtain ⟨h,_,_,b,_⟩ := u.valid _ _ l
  intro j
  exact ⟨(b.origin.pinned.time j).1,(b.origin.pinned.time j).2.trans h.tr.first.mem.2⟩

include card in
lemma slice : TwoLower.Slice (deck p₀ i m.hp) cal A D d M R (lag n w ε) (u.image i) := by
  refine ⟨rfl,i.property.fixed _ m.hp,u.borel,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨h,v,z,b,s⟩ := u.valid _ _ hx
  refine ⟨h,x.1,v,z,b.observed m card,?_⟩
  unfold TwoObserved.joint
  rw [s]
  rfl

def block (u : Restriction p₀ cal A a₀ r₀ H D d M ε)
    (m : Sizes F w A n k D H R) (card : Fintype.card r.J.verts ≤ k)
    (i : Table F r a₀ r₀ H μ₀ D) :
    TwoLower.Block p₀ H (treeRate F w A H D a₀ r₀) cal A D d M R (lag n w ε) :=
  ⟨i.val.1,deck p₀ i m.hp,u.image i,u.slice m card,TwoScales.law _ i.property m.hp⟩

lemma input (p : PinsAt h p₀ i.val.1 a₀ r₀ y₀ v z)
    (b : Fits h p₀ i v z) (l : (y₀,chosen i.val.1 z) ∈ u.keep i) :
    TwoLower.Input h (u.block m card i) y₀ v z :=
  ⟨p.pre.data b i.property m.hp,p.clock,p.short,⟨_,l,rfl⟩⟩

end Restriction

end
end CoulombR12.FreeFactor
