import CoulombR12.BlockVolume.Slice

/-! Disjoint auxiliary slabs pay for the whole grid of possible block dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3
open KeplerVolume (Sample left left_vol right shift shift_vol run iterate_vol state tendsto_run
  group group_vol return_vol transfer)
open DatedPin (Pin)
open JumpReading (source Clue Seen)
open Passages (radius)
open Passages.Marks (wide)
open PinDensity (scaleP)
open MarkPins (signal child)
variable {n i : ℕ} {a T N p q r A h C s t u v M H D R τ ρ ξ δ : ℝ}
    {F : FlowData a T} {x y z : PhasePoint} {W : R3} {J : Set PhasePoint}
    {U : Set Pin} {E : Set (PhasePoint × PhasePoint)} {I : Set ℝ}
attribute [local irreducible] Density.move KeplerVolume.run

abbrev Index (T u : ℝ) := Fin (⌊T/u⌋₊+1)

def date (T u : ℝ) (j : Index T u) := (j.val:ℝ)*u

lemma date_mem (tp : 0 ≤ T) (up : 0 < u) (j : Index T u) : date T u j ∈ Icc 0 T := by
  refine ⟨by unfold date;positivity,(le_div_iff₀ up).mp ?_⟩
  have l := Nat.le_of_lt_succ j.isLt
  exact (Nat.cast_le.mpr l).trans (Nat.floor_le (div_nonneg tp up.le))

lemma select (ht : t ∈ Icc 0 T) (up : 0 < u) :
    ∃ j : Index T u, date T u j ≤ t ∧ |date T u j - t| ≤ u := by
  have p := Nat.floor_mono (div_le_div_of_nonneg_right ht.2 up.le)
  have a := (le_div_iff₀ up).mp (Nat.floor_le (div_nonneg ht.1 up.le))
  have b := (div_lt_iff₀ up).mp (Nat.lt_floor_add_one (t/u))
  refine ⟨⟨_,Nat.lt_succ_of_le p⟩,a,?_⟩
  change |(⌊t/u⌋₊:ℝ)*u-t| ≤ u
  rw [abs_of_nonpos (sub_nonpos.mpr a)]
  linarith only [b]

lemma apart (up : 0 < u) {i j : Index T u} (lt : i < j) :
    date T u i ≤ date T u j - u := by
  have l : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp lt)
  unfold date
  linarith only [mul_le_mul_of_nonneg_right l up.le]

lemma budget (up : 0 < u) (m : MeasurableSet U) (T p : ℝ) :
    ∑ j : Index T u, sliceCost U (date T u j) u p ≤
      2 * volume (closedBall (0:R3) p) * volume U := by
  let Y (j : Index T u) := U ∩ strip (date T u j) u
  have l (i j : Index T u) (lt : i < j) : Disjoint (Y i) (Y j) := by
    refine Set.disjoint_left.mpr ?_
    exact fun _ h k => k.2.1.not_ge (h.2.2.trans (apart up lt))
  have d : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Index T u))) Y := by
    intro i _ j _ e
    exact (lt_or_gt_of_ne e).elim (l i j) (fun h => (l j i h).symm)
  have a : ∀ j ∈ (Finset.univ : Finset (Index T u)), MeasurableSet (Y j) :=
    fun _ _ => m.inter (measurableSet_Ioc.preimage measurable_snd.fst)
  unfold sliceCost
  rw [←Finset.mul_sum]
  apply mul_le_mul_right
  change ∑ j, volume (Y j) ≤ volume U
  rw [←measure_biUnion_finset d a]
  exact measure_mono (iUnion₂_subset (fun _ _ => inter_subset_left))

end
end CoulombR12.BlockVolume
