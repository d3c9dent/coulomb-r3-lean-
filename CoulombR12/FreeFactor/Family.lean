import CoulombR12.FreeFactor.Measure

/-! Sum the original tree-scale choices under their own laws. The result dominates all retained local factors. -/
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

abbrev Family (p₀ : Seat r) (cal : Calibration F.base) (A : Graph.Settings)
    (r₀ : Core r.q r.J → Bool) (H D d M ε : ℝ) :=
  ∀ a₀, Restriction p₀ cal A a₀ r₀ H D d M ε

abbrev Rates (r : Route w U) := Index n (Core r.q r.J) → Config (Core r.q r.J) → ℝ≥0∞

def Bounds (u : Family p₀ cal A r₀ H D d M ε) (f : Rates r) :=
  ∀ a₀, Measurable (f a₀) ∧
    ∀ (h : History F w A n μ₀) (y : Config (Core r.q r.J)) (T : Set (Pins.Times n))
      (v : TreeVolume.Times r.q),
      (u a₀).Recorded h y T v → localFactor h r M T v ≤ f a₀ y

def volume (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    {U : Full n} {r : Route w U} (r₀ : Core r.q r.J → Bool) (H D : ℝ) (f : Rates r) :=
  ∑ a₀, integrate (pinLaw (treeRate F w A H D a₀ r₀)) (f a₀)

def models (u : Family p₀ cal A r₀ H D d M ε) (hp : 0 ≤ H) :=
  ⨆ a₀, ⨆ i : Table F r a₀ r₀ H μ₀ D,
    TwoIntegral.lowIntegral (graph p₀ i.val.1)
      (TwoLower.test (deck p₀ i hp) ((u a₀).image i))

theorem free (m : Sizes F w A n k D H R) (card : Fintype.card r.J.verts ≤ k)
    (u : Family p₀ cal A r₀ H D d M ε) :
    ∃ f, Bounds u f ∧ volume F w A r₀ H D f ≤
      TwoPowers.lowerConstant F w A k * TwoPowers.log n ^ (3*k+6) *
        TwoPowers.power n w μ₀ * models u m.hp := by
  refine ⟨fun a₀ => (u a₀).bill m card,?_,?_⟩
  · exact fun a₀ => ⟨((u a₀).volume m card).1,
      fun _ _ _ _ l => (u a₀).dominates m card l⟩
  exact TwoPowers.sum_low m.ready card _ (fun a₀ => (u a₀).J m card)
    (fun a₀ => ((u a₀).volume m card).2)

def radius (F : FlowData a σ) (w : Coordinates.Range) (k : ℕ) :=
  TwoMotion.H₀ F w k + spanR F.base w.β

lemma pos (F : FlowData a σ) (w : Coordinates.Range) (k : ℕ) :
    0 ≤ radius F w k := add_nonneg (zero_le_one.trans (TwoMotion.H₀_ge ..))
      (zero_le_one.trans (boundsR F.base w.β).1)

end
end CoulombR12.FreeFactor
