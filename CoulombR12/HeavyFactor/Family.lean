import CoulombR12.HeavyFactor.Local

/-! Sum all bins outside the anchor before taking the joint supremum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.HeavyFactor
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
open CoulombR3.Section4.Marginal (trial)
open TwoObserved (Peak)
set_option synthInstance.maxSize 1800
open HeavySetup (Origin)
open TwoScales (Index Table form Before TreeBins anchored)
open TwoImages (Centered Retained centers lift frozen)
open TwoObserved (rad fixedJoint)
open TwoUpper (tailPins)
open TwoWeights (amount event localFactor)
set_option synthInstance.maxSize 2700
variable {n k : ℕ} {a σ D d M Q m₀ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₁}
    {U : Full n} {r : Route w U} {g : Mount r} {c : Pick r}
    {a₀ : Index n (Others g.slot)} {r₀ : Others g.slot → Bool}
    {v : TreeVolume.Times r.q} {z : TwoWeights.omitted r → ℝ}
    {y₀ : Config (Core r.q r.J)} {x₀ : PhasePoint} {T : Set (Pins.Times n)}
    {i : Table F r a₀ r₀ 1 μ₁ D}
    {t₀ : (Core r.q r.J → RoughPin) → ℝ} {C : ℝ≥0∞}

abbrev Family (g : Mount r) (cal : Calibration F.base) (A : Graph.Settings)
    (r₀ : Others g.slot → Bool) (D d m₀ M Q : ℝ) :=
  ∀ a₀, Restriction g cal A a₀ r₀ D d m₀ M Q

abbrev Rates (g : Mount r) := Index n (Others g.slot) → Config (Core r.q r.J) → ℝ≥0∞

def Bounds (u : Family g cal A r₀ D d m₀ M Q) (f : Rates g) :=
  ∀ a₀, (u a₀).Bound (f a₀)

def volume (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    {U : Full n} {r : Route w U} (g : Mount r) (r₀ : Others g.slot → Bool)
    (D : ℝ) (f : Rates g) :=
  ∑ a₀, integrate (anchored F w A 1 D g a₀ r₀) (f a₀)

def models (u : Family g cal A r₀ D d m₀ M Q) := ⨆ a₀, (u a₀).J

theorem heavy (m : Sizes F w A n D)
    (rg : TwoObserved.Range w F cal A (spanR F.base w.β) m₀ n k)
    (l : TwoUpper.Volumes F w A cal m₀ (spanR F.base w.β) k n C)
    (card : Fintype.card r.J.verts ≤ k) (qp : 0 < Q)
    (u : Family g cal A r₀ D d m₀ M Q) :
    ∃ f, Bounds u f ∧ volume F w A g r₀ D f ≤
      TwoPowers.upperConstant F w A k C * TwoPowers.log n ^ (3*k+9) *
        TwoPowers.power n w μ₁ * TwoPowers.inverse n M * ENNReal.ofReal (Q^2) * models u := by
  choose f t using fun a₀ => (u a₀).volume m rg l card qp
  refine ⟨f,fun a₀ => (t a₀).1,?_⟩
  exact TwoPowers.sum_high g m.ready card _ (fun a₀ => (u a₀).J) (fun a₀ => (t a₀).2)

end
end CoulombR12.HeavyFactor
