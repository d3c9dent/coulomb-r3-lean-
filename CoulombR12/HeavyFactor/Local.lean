import CoulombR12.HeavyFactor.JointProjection

/-! Select the chords and their scales from physical observations. Obtain a uniform majorant of the original local factor. -/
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

variable (u : Restriction g cal A a₀ r₀ D d m₀ M Q) (m : Sizes F w A n D)

lemma pick (rk : 2 ≤ graphNullity r.J.coe) : Nonempty (Pick r) := by
  apply Fintype.card_pos_iff.mp
  rw [TwoWeights.size]
  exact mul_pos (by omega) (by omega)

namespace Restriction

/-- This quantifies only over the event BEFORE insertion of the new ball. -/
def Recorded (h : History F w A n μ₁) (y : Config (Core r.q r.J)) (x : PhasePoint)
    (T : Set (Pins.Times n)) (v : TreeVolume.Times r.q) :=
  ∀ z ∈ event r T v, ∃ i, Point h g cal d m₀ M Q i u.clock y x v z ∧
    ((y,x),chosen i.val.1 z) ∈ u.keep i

include m in
lemma record (o : Origin h g cal D d m₀ M Q y₀.1 x₀) (rt : Root h g D u.clock y₀)
    (rk : 2 ≤ graphNullity r.J.coe)
    (p : ∀ z ∈ event r T v, ∀ c, PinsAt h g c a₀ r₀ y₀ v z)
    (retain : ∀ z ∈ event r T v, ∀ i, Point h g cal d m₀ M Q i u.clock y₀ x₀ v z →
      ((y₀,x₀),chosen i.val.1 z) ∈ u.keep i) : u.Recorded h y₀ x₀ T v := by
  obtain ⟨c⟩ := pick rk
  intro z l
  have q := p z l c
  obtain ⟨i,rfl,s⟩ := TwoScales.choose (c:=c) q.pre m.ready
    (CoreGraph.outside_le.trans (TwoLayout.original (Seat.zero r) c)) q.tree zero_le_one m.du
  have y : Point h g cal d m₀ M Q i u.clock y₀ x₀ v z := ⟨o,rt,q,s⟩
  exact ⟨i,y,retain z l i y⟩

lemma covers (l : u.Recorded h y₀ x₀ T v) :
    TwoUpper.Covers (u.block m) h y₀ x₀ T v := by
  intro z b
  obtain ⟨i,j,k⟩ := l z b
  exact ⟨i,u.input m j k⟩

def J := ⨆ i : Table F r a₀ r₀ 1 μ₁ D,
  TwoUpper.total (deck g i) cal (spanR F.base w.β) (u.image i)

def Bound (f : Config (Core r.q r.J) → ℝ≥0∞) :=
  Measurable f ∧
    ∀ (h : History F w A n μ₁) (y : Config (Core r.q r.J)) (x : PhasePoint)
      (T : Set (Pins.Times n)) (v : TreeVolume.Times r.q),
      u.Recorded h y x T v → localFactor h r m₀ T v ≤ f y

include m in
theorem volume (rg : TwoObserved.Range w F cal A (spanR F.base w.β) m₀ n k)
    (l : TwoUpper.Volumes F w A cal m₀ (spanR F.base w.β) k n C)
    (card : Fintype.card r.J.verts ≤ k) (qp : 0 < Q) :
    ∃ f, u.Bound f ∧
    integrate (anchored F w A 1 D g a₀ r₀) f ≤
      (C * TwoPowers.constant F w A k) * TwoPowers.log n ^ (k+9) *
        TwoPowers.power n w μ₁ * TwoPowers.inverse n M * ENNReal.ofReal (Q^2) * u.J := by
  obtain ⟨f,b,t,a⟩ := TwoUpper.local_sum (u.block m) rg m.ready l card le_rfl m.dn m.du qp
  refine ⟨f,⟨b,fun _ _ _ _ _ h => t _ _ _ _ _ (u.covers m h)⟩,?_⟩
  exact a.trans (TwoPowers.high m.ready card (TwoScales.card r a₀ r₀ _ _ _ _))

end Restriction

end
end CoulombR12.HeavyFactor
