import CoulombR12.JacobiDetails.Flow

/-! Restoring the omitted terms recovers precisely the physical system. The exterior rows are fixed along the entire interpolation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.JacobiDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Diagonal Orbit Coordinates
set_option synthInstance.maxSize 8192
variable {n : ℕ} {P Q : GroupSystem n} {V : Set (Fin n)}

def extra (M : SimpleGraph V) := edges (⊤ : SimpleGraph V) \ edges M

theorem restore (T : Twin P Q) (M : SimpleGraph V) :
    T.whole = T.ref M + boost (T.pile (extra M) + T.feedback V) := by
  have sub : edges M ⊆ edges (⊤ : SimpleGraph V) := fun _ h =>
    edges_iff.mpr (SimpleGraph.edgeSet_mono (le_top (a:=M)) (edges_iff.mp h))
  have ds : Disjoint (edges M) (extra M) :=
    Finset.disjoint_left.mpr (fun _ he h => (Finset.mem_sdiff.mp h).2 he)
  have u : edges M ∪ extra M = edges (⊤ : SimpleGraph V) := Finset.union_sdiff_of_subset sub
  rw [T.full_eq V, ← u,T.extend _ _ ds,
    add_boost,← add_assoc]
  rfl

theorem terms (T : Twin P Q) (M : SimpleGraph V) (i : V)
    (t : Seg (duration P Q)) (x : State n) :
    (T.pile (extra M) + T.feedback V) i t x =
      (∑ j ∈ Finset.univ.filter (fun j => i ≠ j ∧ ¬ M.Adj i j),
        T.block i j t ((x i).1-(x j).1)) -
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ V), T.block i j t (x j).1 := by
  change T.pile (extra M) i t x + T.feedback V i t x = _
  rw [T.pile_val,T.feedback_val,Finset.sum_filter,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [extra,Finset.mem_sdiff,edges_iff,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
  rfl

theorem outside (T : Twin P Q) (M : SimpleGraph V) (r : ℝ)
    (j : Fin n) (hj : j ∉ V) (t : Seg (duration P Q)) (x : State n) :
    stage (T.ref M) (boost (T.pile (extra M) + T.feedback V)) r t x j = T.whole t x j := by
  change (T.base (edges M) t x + r • (boost _ t x)) j = _
  rw [Pi.add_apply,Pi.smul_apply,boost_off _ _ _ hj,T.base_out _ hj,smul_zero,add_zero]

end
end CoulombR12.JacobiDetails
