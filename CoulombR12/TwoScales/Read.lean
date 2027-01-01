import CoulombR12.TwoScales.Deck

/-! Dyadic tree scales can be chosen first and chord scales can then depend on every omitted time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoScales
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
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint} {i : PairBin n}
    {U : Full n} {r : Route w U} {g : Mount r}

variable {B₀ : SimpleGraph r.J.verts} {s₀ : Slots B₀ (I ⊕ Fin 2)}
    {t₀ : Pins.Times n} {d₀ : Pattern n I} {p₀ : I → RoughPin}
    {a₀ : Index n I} {r₀ : I → Bool} {b : Index n (Fin 2)}

/-- A retained pin record with no bin choices on the chords yet. -/
structure Before (h : History F w A n μ) (r : Route w U)
    {B₀ : SimpleGraph r.J.verts} (s : Slots B₀ (I ⊕ Fin 2)) (t₀ : Pins.Times n)
    (p₀ : I → RoughPin) (r₀ : I → Bool) : Prop where
  dates : ∀ e ∈ (Seeds.graphOf r).edgeSet, t₀ e ∈ Icc (-a) h.P.t₁
  plain : ∀ i, r₀ i = false →
    Signed (p₀ i).2 (castPin (TwoObserved.date r s t₀ (.inl i))
      (TwoObserved.phase h r s t₀ (.inl i)))

def TreeBins (h : History F w A n μ) (r : Route w U)
    {B₀ : SimpleGraph r.J.verts} (s : Slots B₀ (I ⊕ Fin 2)) (t₀ : Pins.Times n)
    (a₀ : Index n I) :=
  ∀ i, TwoFee.Bin n (TwoObserved.phase h r s t₀ (.inl i))
    (p (spanR F.base w.β) (a₀ i)) (q (a₀ i))

namespace Before
variable (x : Before h r s₀ t₀ p₀ r₀) (k₀ : Available F w A n) (sub : B₀ ≤ r.J.coe)
include x k₀ sub

lemma phase (j : I ⊕ Fin 2) :
    TwoObserved.phase h r s₀ t₀ j ∈ FreePin.phase n (infR F.base w.β) (spanR F.base w.β) := by
  have a := x.dates _ (TwoObserved.mapped (SimpleGraph.edgeSet_mono sub
    (SimpleGraph.mem_edgeFinset.mp (s₀.mem j))))
  have l := k₀.here h (TwoObserved.actual h r s₀ j) a.2
  have m := l.phase
  rw [h.count] at m
  exact m

lemma mark (j : I ⊕ Fin 2) :
    TreeVolume.Mark n (spanR F.base w.β) (TwoObserved.phase h r s₀ t₀ j) :=
  Spread.physical_mark k₀.sample.big k₀.sample.rad k₀.sample.min (x.phase k₀ sub j)

lemma choose_tree : ∃ a₀, TreeBins h r s₀ t₀ a₀ := by
  choose f a using fun i => TwoScales.select k₀.sample (x.phase k₀ sub (.inl i))
  exact ⟨f,a⟩

lemma choose_chords (t : TreeBins h r s₀ t₀ a₀) :
    ∃ b, (Pattern.mk a₀ r₀ b).Accepts (spanR F.base w.β) (TwoObserved.phase h r s₀ t₀) := by
  choose f a using fun i => TwoScales.select k₀.sample (x.phase k₀ sub (.inr i))
  refine ⟨f,?_⟩
  rintro (i|i)
  · exact t i
  exact a i

lemma legal (hp : 0 ≤ H) (du : D ≤ 1/18)
    (u : d₀.Accepts (spanR F.base w.β) (TwoObserved.phase h r s₀ t₀)) :
    d₀.Legal (spanR F.base w.β) (TwoFee.gate F w H) μ D :=
  d₀.legal u (x.mark k₀ sub) du hp (k₀.small h)

end Before

end
end CoulombR12.TwoScales
