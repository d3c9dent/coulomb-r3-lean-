import CoulombR3.Section2.Allocation

/-! Edge allocations are needed only on the hosts and subgraphs with edges. Isolated-vertex values remain arbitrary. -/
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

def admits (F : ConnStampedSubgraph G S → ℝ) :=
  ∀ H : ConnStampedSubgraph G S, 1 ≤ edgeCount H.1 →
    ∃ a : Sym2 V → ℝ, (∀ e ∈ edges H, 0 ≤ a e) ∧ F H = ∑ e ∈ edges H, a e ∧
      ∀ J : ConnStampedSubgraph G S, J.1 ≤ H.1 → 1 ≤ edgeCount J.1 → F J ≤ ∑ e ∈ edges J, a e

theorem restricted (h : Allocated F) : admits F := by
  intro H _
  obtain ⟨a,u,e,b⟩ := h H
  exact ⟨a,u,e,fun J s _ => b J s⟩

theorem charge {ι : Type*} [Fintype ι] {H : ConnStampedSubgraph G S} {p : ℕ}
    {J : ι → ConnStampedSubgraph G S} (h : IsExactCover H p J) (a : Sym2 V → ℝ) :
    (∑ i, ∑ e ∈ edges (J i), a e) = p * ∑ e ∈ edges H, a e := by
  have eq (i : ι) : ∑ e ∈ edges (J i), a e =
      ∑ e ∈ edges H, if e ∈ edges (J i) then a e else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (sub (h.1 i))]
  simp_rw [eq]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have c : (Finset.univ.filter fun i => e ∈ edges (J i)).card = p := by
    simpa [edges,Nat.card_eq_fintype_card,Fintype.card_subtype] using
      h.2.2 e (by simpa [edges] using he)
  rw [← Finset.sum_filter,Finset.sum_const,c,nsmul_eq_mul]

theorem cover {ι : Type*} [Fintype ι] {H : ConnStampedSubgraph G S} {p : ℕ}
    {J : ι → ConnStampedSubgraph G S} (hf : admits F) (e : 1 ≤ edgeCount H.1)
    (h : IsExactCover H p J) : ∑ i, F (J i) ≤ p * F H := by
  obtain ⟨a,_,u,v⟩ := hf H e
  rw [u,←charge h a]
  exact Finset.sum_le_sum fun i _ => v (J i) (h.1 i) (h.2.1 i)

theorem penalty (hf : admits F) (hq : PaperCover Q) (hn : ∀ H, 0 ≤ Q H) :
    PaperCover (fun H => Q H * Real.exp (-F H)) := by
  intro ι _ H p J he hp h
  rw [mul_pow,Finset.prod_mul_distrib,← Real.exp_natCast_mul,← Real.exp_sum,
    Finset.sum_neg_distrib,mul_neg]
  exact mul_le_mul (hq H p J he hp h) (Real.exp_le_exp.mpr (neg_le_neg (cover hf he h)))
    (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => hn _)

end
end CoulombR12.AllocationDetails
