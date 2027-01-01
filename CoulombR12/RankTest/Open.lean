import CoulombR12.RankTest.Flight

/-! Rank stability, closed transported supports and reversal of (S). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RankTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}

theorem open_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    IsOpen {A : E →L[ℝ] R3 | n ≤ rank A} := by
  have e : {A : E →L[ℝ] R3 | n ≤ rank A} =
      {A : E →L[ℝ] R3 | (n : Cardinal) ≤ A.toLinearMap.rank} := by
    ext A
    change n ≤ Module.finrank ℝ A.toLinearMap.range ↔
      (n : Cardinal) ≤ Module.rank ℝ A.toLinearMap.range
    rw [← Module.finrank_eq_rank]
    exact_mod_cast Iff.rfl
  rw [e]
  exact isOpen_setOfPred_nat_le_rank n

lemma rank_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] R3) (e : α ≠ 0) : rank (α • A) = rank A := by
  change Module.finrank ℝ (α • A.toLinearMap).range = _
  rw [LinearMap.range_smul _ _ e]
  rfl

lemma matrix_rank (P : Density T) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (ne : b ≠ a) (z : PhasePoint) :
    rank (matrix P a b z) = rank (blockB P a b z) := by
  rw [matrix_eq P ha hb ne,rank_smul _ (inv_ne_zero (sub_ne_zero.mpr ne))]

lemma rank_injective (A : End3) (h : Injective A) : rank A = 3 := by
  rw [rank,LinearMap.finrank_range_of_inj (f:=A.toLinearMap) h]
  simp [R3]

lemma id_rank : rank (ContinuousLinearMap.id ℝ R3) = 3 :=
  rank_injective _ injective_id

def occupied (P : Density T) := tsupport (P.f 0)

theorem compact_occupied (P : Density T) (ht : 0 ≤ T) : IsCompact (occupied P) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhasePoint) P.c₀)
  intro z hz
  exact mem_closedBall_zero_iff.mpr (P.jet.supp _ (left_mem_Icc.mpr ht) z hz)

lemma transport (P : Density T) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) : MapsTo (P.move a b) (tsupport (P.f a)) (tsupport (P.f b)) := by
  have m : MapsTo (P.move a b) (support (P.f a)) (support (P.f b)) :=
    fun z hz => by
      change P.f b (P.move a b z) ≠ 0
      rw [P.move_conserves ha hb]
      exact hz
  exact m.closure (P.move_cont continuous_const continuous_const continuous_id)

/-- Condition (S), on the closed support at the time of launch. -/
def S (P : Density T) := ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b →
  ∀ z ∈ tsupport (P.f a), 2 ≤ rank (blockB P a b z)

theorem reverse (P : Density T) (h : S P) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (ne : b ≠ a) (z : PhasePoint) (hz : z ∈ tsupport (P.f a)) :
    2 ≤ rank (blockB P a b z) := by
  rcases ne.lt_or_gt with l|l
  · rw [← rank_reverse P ha hb]
    exact h b hb a ha l _ (transport P ha hb hz)
  exact h a ha b hb l z hz

end
end CoulombR12.RankTest
