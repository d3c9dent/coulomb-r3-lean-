import CoulombR12.TwoWeights.Pairs

/-! The seed cost with B0 = 1, its weak-edge multiplier and the full set of omitted coordinates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoWeights
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁)
open FirstEquality (retained Rest)
open TreeVolume (label Times)
open Specification (probability probabilities omittedIntegral)
open Seeds (graphOf invFactor)
open TwoIntegral (History)
open scoped Interval ContDiff
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ H d μ M Q X δ t : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Specification.Route w U}
    {j : Sym2 (Fin n)} {g : LocalEdge h.P}

def localFactor (h : History F w A n μ) (r : Specification.Route w U)
    (M : ℝ) (T : Set (Pins.Times n)) (v : Times r.q) :=
  MixedPins.totalPrice F.base A r.q r.F (Chords.inside r.q r.J) h.hn h.hc *
    Seeds.raw w F.base A M r h.hn h.hc T 1 v

def claims (h : History F w A n μ) (r : Specification.Route w U) (X : ℝ) :=
  X = 0 ∨ ∃ j ∈ tree r, (n:ℝ)^X ≤ PairKernel.mass F.base A (labels h.hn h.hc j)

def event (r : Specification.Route w U) (T : Set (Pins.Times n)) (v : Times r.q) :=
  {z : omitted r → ℝ | Specification.stitch r.q (v,z) ∈ T}

namespace Source
variable (z : Source h r cal d M) {T : Set (Pins.Times n)} {v : Times r.q}
include z

lemma weak_unit :
    MixedPins.totalPrice F.base A r.q r.F (Chords.inside r.q r.J) h.hn h.hc = 1 := by
  apply Finset.prod_eq_one
  intro i m
  unfold MixedPins.weakPrice
  split
  · rfl
  have e := z.unit_ratio (show label r.q i ∈ (graphOf r).edgeSet from (Finset.mem_filter.mp m).2)
  exact (congrArg ENNReal.ofReal e).trans ENNReal.ofReal_one

lemma split :
    localFactor h r M T v =
      invFactor w F.base A r h.hn h.hc * Measure.pi (ν h r M) (event r T v) := by
  rw [localFactor,z.weak_unit,one_mul,Seeds.raw,min_self,mul_one]
  rfl

lemma inverse (c : claims h r X) : invFactor w F.base A r h.hn h.hc ≤ amount n w X := by
  rcases c with rfl|⟨j,b,u⟩
  · exact z.low
  exact z.high b u

/-- Finite union prior to projection. The covering index can depend on
all the omitted times, including coordinates not in the pair. -/
lemma sum {Ω : Type} [Fintype Ω] {sets : Ω → Set (omitted r → ℝ)}
    {f : Ω → ℝ≥0∞} (c : claims h r X)
    (cover : ∀ p ∈ event r T v, ∃ i, p ∈ sets i)
    (bill : ∀ i, Measure.pi (ν h r M) (sets i) ≤ f i) :
    localFactor h r M T v ≤ amount n w X * ∑ i, f i := by
  rw [z.split]
  apply mul_le_mul' (z.inverse c)
  refine (measure_mono (show event r T v ⊆ ⋃ i, sets i from
    fun p m => mem_iUnion.mpr (cover p m))).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun i _ => bill i

lemma fixed (c : claims h r X) {b : ℝ≥0∞}
    (bill : Measure.pi (ν h r M) (event r T v) ≤ b) :
    localFactor h r M T v ≤ amount n w X * b := by
  rw [z.split]
  exact mul_le_mul' (z.inverse c) bill

end Source

end
end CoulombR12.TwoWeights
