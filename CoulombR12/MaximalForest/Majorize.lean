import CoulombR3.Section2.ReduceBind

/-! Threshold counts on two equicardinal edge sets compare the total weights, including signed weights and ties. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MaximalForest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
set_option synthInstance.maxSize 8192

theorem majorize {I : Type*} [DecidableEq I] (w : I → ℝ) (S T : Finset I)
    (eq : S.card = T.card)
    (h : ∀ x, (S.filter fun i => x ≤ w i).card ≤ (T.filter fun i => x ≤ w i).card) :
    ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi,mi⟩ := S.exists_max_image w ne
      have nt : T.Nonempty := Finset.card_pos.mp (eq ▸ Finset.card_pos.mpr ne)
      obtain ⟨j,hj,mj⟩ := T.exists_max_image w nt
      have le : w i ≤ w j := by
        have a := Finset.card_pos.mpr (show (S.filter fun k => w i ≤ w k).Nonempty from
          ⟨i, Finset.mem_filter.mpr ⟨hi,le_rfl⟩⟩)
        obtain ⟨k,hk⟩ := Finset.card_pos.mp (a.trans_le (h _))
        obtain ⟨hk,hik⟩ := Finset.mem_filter.mp hk
        exact hik.trans (mj k hk)
      have low : ∑ k ∈ S.erase i, w k ≤ ∑ k ∈ T.erase j, w k := by
        apply ih _ (Finset.erase_ssubset hi)
        · rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj,eq]
        intro x
        by_cases u : x ≤ w i
        · rw [Finset.filter_erase,Finset.filter_erase,
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi,u⟩),
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hj,u.trans le⟩)]
          exact Nat.sub_le_sub_right (h x) 1
        · have e : (S.erase i).filter (fun k => x ≤ w k) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro k hk
            have v := Finset.mem_filter.mp hk
            exact u (v.2.trans (mi k (Finset.mem_of_mem_erase v.1)))
          rw [e,Finset.card_empty]
          exact Nat.zero_le _
      rw [←Finset.add_sum_erase S w hi,←Finset.add_sum_erase T w hj]
      exact add_le_add le low
    · have e := Finset.not_nonempty_iff_eq_empty.mp ne
      have a : T = ∅ := Finset.card_eq_zero.mp (eq.symm.trans (by simp [e]))
      simp [e,a]

end
end CoulombR12.MaximalForest
