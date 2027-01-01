import CoulombR12.HeavyFactor.Pins

/-! The Borel support after fixing the comparison pair is obtained from one original compact projection. -/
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

/-- The center of the second averaging ball, the old root and both omitted
dates are retained jointly, before the change of variables. -/
structure Restriction (g : Mount r) (cal : Calibration F.base) (A : Graph.Settings)
    (a₀ : Index n (Others g.slot)) (r₀ : Others g.slot → Bool) (D d m₀ M Q : ℝ) where
  clock : (Core r.q r.J → RoughPin) → ℝ
  keep : Table F r a₀ r₀ 1 μ₁ D → Set (Centered (Core r.q r.J))
  compact : ∀ i, IsCompact (keep i)
  valid : ∀ i x, x ∈ keep i →
    ∃ (h : History F w A n μ₁) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ),
      Point h g cal d m₀ M Q i clock x.1.1 x.1.2 v z ∧ chosen i.val.1 z = x.2

namespace Restriction
variable (u : Restriction g cal A a₀ r₀ D d m₀ M Q) (m : Sizes F w A n D)

def image (i : Table F r a₀ r₀ 1 μ₁ D) :=
  frozen F cal (spanR F.base w.β) g i.val.1 '' lift (rad n) (u.keep i)

lemma borel : MeasurableSet (u.image i) :=
  TwoImages.fixed_image (TwoImages.lift_compact (u.compact i) _).measurableSet

include m in
lemma admissible (x : Retained (Core r.q r.J)) (l : x ∈ lift (rad n) (u.keep i)) :
    let b := frozen F cal (spanR F.base w.β) g i.val.1 x
    TwoUpper.Admissible (deck g i) cal A d m₀ (spanR F.base w.β) M Q b.1 b.2 := by
  rcases x with ⟨⟨p,x⟩,φ⟩
  obtain ⟨y,t,a₁,vp,near⟩ := l
  obtain ⟨h,v,z,b,k⟩ := u.valid _ _ a₁
  change y.1 = p at vp
  change chosen i.val.1 z = φ at k
  subst p φ
  exact ⟨h,tailPins g y.1,t,v,z,b.observed m,near,rfl⟩

include m in
lemma slice : TwoUpper.Slice (deck g i) cal A D d m₀ (spanR F.base w.β) M Q (u.image i) := by
  refine ⟨rfl,i.property.fixed _ zero_le_one,u.borel,?_⟩
  rintro y l ⟨x,hx,e⟩
  have v := u.admissible m x hx
  dsimp only at v
  rw [e] at v
  exact v

include m in
lemma retained (y : Config (Core r.q r.J)) (x : PhasePoint)
    (l : (y,x) ∈ centers (u.keep i)) :
    TwoUpper.Center (deck g i) cal A d m₀ (spanR F.base w.β) M Q u.clock y x := by
  obtain ⟨⟨⟨y',x'⟩,φ⟩,t,e⟩ := l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨h,v,z,b,_⟩ := u.valid _ _ t
  exact ⟨h,v,z,b.observed m,b.root.date,b.root.near.trans m.box⟩

def block (u : Restriction g cal A a₀ r₀ D d m₀ M Q) (m : Sizes F w A n D)
    (i : Table F r a₀ r₀ 1 μ₁ D) :
    TwoUpper.Block g 1 (anchored F w A 1 D g a₀ r₀) cal A D d m₀ (spanR F.base w.β) M Q :=
  ⟨i.val.1,deck g i,u.image i,u.slice m,TwoScales.anchor_law i.property zero_le_one,
    u.clock,centers (u.keep i),TwoImages.centers_compact (u.compact i),u.retained m⟩

lemma input (p : Point h g cal d m₀ M Q i u.clock y₀ x₀ v z)
    (l : ((y₀,x₀),chosen i.val.1 z) ∈ u.keep i) :
    z ∈ (u.block m i).subset h y₀ x₀ v := by
  refine ⟨p.observed m,⟨_,l,rfl⟩,?_⟩
  intro x near
  exact ⟨_,TwoImages.lift_mem l near,rfl⟩

end Restriction

end
end CoulombR12.HeavyFactor
