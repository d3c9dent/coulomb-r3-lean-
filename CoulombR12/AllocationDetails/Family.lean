import CoulombR12.AllocationDetails.Charge

/-! Sum any finite family of edge penalties and apply the size cutoff to the resulting weighted graph product. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.AllocationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Allocation
variable {V : Type u} {S : Type v} [Fintype V] {G : SimpleGraph V}
    {F Q : ConnStampedSubgraph G S → ℝ}
set_option synthInstance.maxSize 8192

theorem family {ι : Type*} [Fintype ι] (f : ι → ConnStampedSubgraph G S → ℝ)
    (h : ∀ i, admits (f i)) : admits (fun H => ∑ i, f i H) := by
  intro H e
  choose a pos eq sub using fun i => h i H e
  refine ⟨fun d => ∑ i, a i d,fun d hd => Finset.sum_nonneg fun i _ => pos i d hd,?_,?_⟩
  · simp_rw [eq]
    rw [Finset.sum_comm]
  · intro J le p
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => sub i J le p

theorem finite_penalties [Fintype S] {ι : Type*} [Fintype ι]
    (w : Sym2 V → Option S → ℝ) (hw : ∀ e l, 0 ≤ w e l)
    (f : ι → ConnStampedSubgraph G S → ℝ) (h : ∀ i, admits (f i)) (m : ℕ) :
    PaperCover (G:=G) (fun H => if edgeCount H.1 ≤ m then
      edgeProduct w H * Real.exp (-(∑ i, f i H)) else 0) := by
  have nonneg (H : ConnStampedSubgraph G S) : 0 ≤ edgeProduct w H :=
    Finset.prod_nonneg fun _ _ => hw _ _
  have eq : PaperCover (G:=G) (edgeProduct w) := by
    intro ι _ H p J _ _ v
    exact (exact_product v w).le
  have hp : PaperCover (G:=G) (S:=S) (fun H => edgeProduct w H *
      Real.exp (-(∑ i, f i H))) := penalty (family f h) eq nonneg
  intro K _ H p J u v r
  exact Allocation.cutoff hp (fun K => mul_nonneg (nonneg K) (Real.exp_pos _).le)
    m H p J u v r

end
end CoulombR12.AllocationDetails
