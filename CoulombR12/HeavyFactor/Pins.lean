import CoulombR12.HeavySetup.Origin

/-! Heavy data before freezing the two endpoints. The root can be anywhere in the original tree. -/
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

structure Sizes (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (D : ℝ) : Prop where
  ready : Available F w A n
  large : HeavySetup.Uniform F w A n
  box : 2*boxScaleP0 n D ≤ rad n
  dn : 0 ≤ D
  ds : 3*D ≤ 2*μ₁

lemma Sizes.du (m : Sizes F w A n D) : D ≤ 1/18 := by
  have a₁ : 2*μ₁ ≤ 1/10 := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  linarith [m.ds]

theorem boxes : ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 3*D ≤ μ₁ → 2*boxScaleP0 n D ≤ rad n := by
  have p : 0 < μ₁ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  filter_upwards [((tendsto_rpow_atTop p).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with n b u
  intro D t
  have q : 1 ≤ (n:ℝ) := by exact_mod_cast u
  have v := zero_lt_one.trans_le q
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^μ₁ from b)
    (boxScaleP0_pos v).le).trans
  rw [boxScaleP0,←Real.rpow_add v,←Real.rpow_add v]
  apply Real.rpow_le_rpow_of_exponent_le q
  linarith

/-- All observed translations and dates before inserting comparison paths. -/
structure PinsAt (h : History F w A n μ₁) (g : Mount r) (c : Pick r)
    (a₀ : Index n (Others g.slot)) (r₀ : Others g.slot → Bool)
    (y : Config (Core r.q r.J)) (v : TreeVolume.Times r.q)
    (z : TwoWeights.omitted r → ℝ) : Prop where
  clock : ∀ j, clocks y.1 j = v j.val
  pre : Before h r (aside g c) (Specification.stitch r.q (v,z)) (tailPins g y.1) r₀
  tree : TreeBins h r (aside g c) (Specification.stitch r.q (v,z)) a₀
  short : ∀ j, spread r (Specification.stitch r.q (v,z)) (tips (c j)) ≤ TwoCover.radius F

def Fits (h : History F w A n μ₁) (g : Mount r)
    {a₀ : Index n (Others g.slot)} {r₀ : Others g.slot → Bool}
    (i : Table F r a₀ r₀ 1 μ₁ D)
    (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) :=
  (form a₀ r₀ i.val).Accepts (spanR F.base w.β)
    (TwoObserved.phase h r (aside g i.val.1) (Specification.stitch r.q (v,z)))

structure Root (h : History F w A n μ₁) (g : Mount r) (D : ℝ)
    (t₀ : (Core r.q r.J → RoughPin) → ℝ) (y : Config (Core r.q r.J)) : Prop where
  date : t₀ y.1 ∈ Icc (-a) h.P.t₁
  near : ‖y.2-actual h.P (code r g.layout.root) (t₀ y.1)‖ ≤ 2*boxScaleP0 n D

structure Point (h : History F w A n μ₁) (g : Mount r) (cal : Calibration F.base)
    {a₀ : Index n (Others g.slot)} {r₀ : Others g.slot → Bool}
    (d m₀ M Q : ℝ) (i : Table F r a₀ r₀ 1 μ₁ D)
    (t₀ : (Core r.q r.J → RoughPin) → ℝ) (y : Config (Core r.q r.J))
    (x : PhasePoint) (v : TreeVolume.Times r.q) (z : TwoWeights.omitted r → ℝ) : Prop where
  origin : Origin h g cal D d m₀ M Q y.1 x
  root : Root h g D t₀ y
  pins : PinsAt h g i.val.1 a₀ r₀ y v z
  fits : Fits h g i v z

def deck (g : Mount r)
    {a₀ : Index n (Others g.slot)} {r₀ : Others g.slot → Bool}
    (i : Table F r a₀ r₀ 1 μ₁ D) :=
  i.property.deck (aside g i.val.1) (gate_one F w zero_le_one)

lemma Point.observed (m : Sizes F w A n D)
    (b : Point h g cal d m₀ M Q i t₀ y₀ x₀ v z) :
    TwoUpper.Point h (deck g i) cal d m₀ (spanR F.base w.β) M Q y₀.1 x₀ v z := by
  have o := b.origin
  refine ⟨o.source,o.host,o.peak,b.pins.clock g.slot,fun j => b.pins.clock j.val,
    b.pins.pre.data b.fits i.property zero_le_one,?_,b.pins.short⟩
  unfold tailPins
  rw [merge_all]
  exact o.center m.large m.ds

end
end CoulombR12.HeavyFactor
