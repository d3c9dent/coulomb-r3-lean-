import CoulombR12.TwoSheet.Projection
import CoulombR12.CycleStage.Paid

/-! Input from growth and the exact physical weights after cancellation, Section twomarks. -/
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

def loss (w : Coordinates.Range) := 500*((w.g:ℝ)+1)^3*w.α

lemma allowance (w : Coordinates.Range) : w.α + Binned.extra w ≤ loss w := by
  have z : 1 ≤ ((w.g:ℝ)+1)^3 := one_le_pow₀ (by simp)
  unfold Binned.extra loss
  nlinarith [w.ha,mul_le_mul_of_nonneg_right z w.ha.le]

def tree (r : Specification.Route w U) :=
  retained U r.q.tree ∩ Reduction.edges (graphOf r)

abbrev omitted (r : Specification.Route w U) := Rest (label r.q)

def value (h : History F w A n μ) := Flight.adjusted F A (labels h.hn h.hc)

def edge (h : History F w A n μ) (r : Specification.Route w U) (j : omitted r) :=
  labels h.hn h.hc j.val

def amount (n : ℕ) (w : Coordinates.Range) (X : ℝ) :=
  ENNReal.ofReal ((n:ℝ)^(loss w-X))

/-- Conditions on the unmarked enlargement, before choosing any dates.
In particular no bound on the product of inverse weights is assumed. -/
structure Source (h : History F w A n μ) (r : Specification.Route w U)
    (cal : Calibration F.base) (d M : ℝ) : Prop where
  schedule : Dates.Schedule cal A w.p d M h.P
  off : ∀ j ∈ (graphOf r).edgeSet, ¬Marks.marked F.base A.ψ (labels h.hn h.hc j)
  above : ∀ j ∈ (graphOf r).edgeSet, (n:ℝ)^(-(4*w.α)) ≤
    Graph.sums F.base A (labels h.hn h.hc) h.P.t₁ j
  caps : 4*w.α < min A.κ (10*A.a)
  debit : Reduction.loss n (value h) (graphOf r) ≤ loss w

namespace Source
lemma of_stage {i₁ i₂ : ℕ} {Y : Full n} {E : Finset (Sym2 (Fin n))}
    {β η : ℝ} (st : CycleStage.Stage F w A β η k h.hn h.hc i₁ i₂ Y (graphOf r) E)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (sch : Dates.Schedule cal A w.p d M h.P)
    (off : ∀ j ∈ (graphOf r).edgeSet, ¬Marks.marked F.base A.ψ (labels h.hn h.hc j)) :
    Source h r cal d M :=
  ⟨sch,off,st.lower ep,caps,(st.budget h.tr ep caps).trans (allowance w)⟩

variable (z : Source h r cal d M)
include z

lemma same (m : j ∈ (graphOf r).edgeSet) :
    Graph.sums F.base A (labels h.hn h.hc) h.P.t₁ j = PairKernel.mass F.base A
      (labels h.hn h.hc j) := by
  have b := z.above _ m
  rw [←h.count] at b
  exact (z.schedule.setup.fixed (z.off j m) b z.caps).trans (z.schedule.setup.real_end _ _ _)

lemma physical (m : j ∈ (graphOf r).edgeSet) :
    value h j = PairKernel.mass F.base A (labels h.hn h.hc j) := by
  rw [value,Flight.adjusted,ite_eq_right (z.off j m)]
  rfl

lemma floor (m : j ∈ (graphOf r).edgeSet) :
    (n:ℝ)^(-(4*w.α)) ≤ PairKernel.mass F.base A (labels h.hn h.hc j) :=
  (z.above j m).trans_eq (z.same m)

end Source

end
end CoulombR12.TwoWeights
