import CoulombR12.TwoWeights.Seed

/-! The two inverse-weight bounds with delta_A, including the retained heavy edge. -/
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

namespace Source
variable (z : Source h r cal d M)
include z

lemma identity : invFactor w F.base A r h.hn h.hc =
    ENNReal.ofReal (∏ e ∈ tree r, (value h e)⁻¹) := by
  rw [invFactor,Chords.inverse_eq z.schedule]
  apply congrArg ENNReal.ofReal
  apply Finset.prod_congr rfl
  intro e m
  have l : e ∈ (graphOf r).edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp m).2
  rw [(z.same l).trans (z.physical l).symm]

lemma unit_ratio (m : j ∈ (graphOf r).edgeSet) :
    Graph.ratio F.base A (labels h.hn h.hc j) h.P.t₁ = 1 := by
  have c := z.same m
  rw [Graph.sums,Graph.total,ite_eq_right (z.off j m)] at c
  rw [Graph.ratio,c,z.schedule.setup.real_end]
  exact div_self (lt_of_lt_of_le (Real.rpow_pos_of_pos (TwoSheet.count_pos h) _)
    (z.floor m)).ne'

lemma assigned {L : Finset (Sym2 (Fin n))} (u : L ⊆ tree r)
    (p : (n:ℝ)^X ≤ ∏ e ∈ L, value h e) :
    invFactor w F.base A r h.hn h.hc ≤ amount n w X := by
  rw [z.identity]
  have pp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by have := h.hn;omega)
  exact ENNReal.ofReal_le_ofReal (VelocityTest.sub_product pp (Flight.adjusted_pos h.tr) u
    Finset.inter_subset_right p z.debit)

lemma low : invFactor w F.base A r h.hn h.hc ≤ amount n w 0 :=
  z.assigned (Finset.empty_subset _) (by simp)

lemma high (m : j ∈ tree r) (weight : (n:ℝ)^X ≤
    PairKernel.mass F.base A (labels h.hn h.hc j)) :
    invFactor w F.base A r h.hn h.hc ≤ amount n w X := by
  apply z.assigned (Finset.singleton_subset_iff.mpr m)
  rw [Finset.prod_singleton,z.physical ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp m).2)]
  exact weight

end Source

end
end CoulombR12.TwoWeights
