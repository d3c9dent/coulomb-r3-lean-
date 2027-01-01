import CoulombR12.RankDetails.Deficit

/-! The actual two-projection split and summation over distinguished chains. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p K R g h d f : ℕ}
set_option synthInstance.maxSize 8192

theorem small (F : Finset (Sym2 V)) (g : ℕ) (hg : 5 ≤ g)
    (H : {H : ConnStampedSubgraph G S // HasSmallBlocks F H g}) :
    (∑ i : Fin 2, (1-cube g (stampedRank F (smallBlockPairOn F g hg H i).1))) < 1 := by
  rw [Fin.sum_univ_two]
  apply two_loss (by omega)
  · have a := smallBlockPairOn_rank0 F g hg H
    exact_mod_cast ((div_le_iff₀' (by norm_num : (0:ℝ)<5)).mp a)
  · have a := smallBlockPairOn_rank1 F g hg H
    exact_mod_cast ((div_le_iff₀' (by norm_num : (0:ℝ)<5)).mp a)

lemma split_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι)
    (val : ι → ℝ) (a b : ℝ) (hval : ∀ i, val i = if i ∈ D then b else a) :
    ∑ i, val i = ((Nat.card ι - D.card:ℕ):ℝ)*a + (D.card:ℝ)*b := by
  rw [← Finset.sum_add_sum_compl D,add_comm]
  have x := Finset.sum_congr (s₁:=D) (f:=val) (g:=fun _ => b) rfl
    (fun i hi => (hval i).trans (ite_eq_left hi))
  have y := Finset.sum_congr (s₁:=Dᶜ) (f:=val) (g:=fun _ => a) rfl
    (fun i hi => (hval i).trans (ite_eq_right (Finset.mem_compl.mp hi)))
  rw [x,y,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Finset.card_compl,Nat.card_eq_fintype_card]

end
end CoulombR12.RankDetails
