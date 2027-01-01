import CoulombR12.PieceDetails.Geometric
import CoulombR12.PieceDetails.Tree

/-! Rank-window sums and the precise geometric majorant on the two intervals. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

variable [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

def window (F : Finset (Sym2 V)) (J : Finset ℕ) : Finset (ConnStampedSubgraph G (Fin m)) :=
  Finset.univ.filter (fun X => stampedRank F X.1 ∈ J)

theorem window_sum (F : Finset (Sym2 V)) (J : Finset ℕ) (W : Graph → ℝ) :
    ∑ X ∈ window F J, W X = ∑ j ∈ J, rankSum F W j := by
  unfold window rankSum
  rw [Finset.sum_filter,Finset.sum_comm (s:=J)]
  exact Finset.sum_congr rfl fun X _ => by simp

lemma window_le (F : Finset (Sym2 V)) (J : Finset ℕ) (W : Graph → ℝ)
    {a : ℝ} (h : ∀ j ∈ J, rankSum F W j ≤ a) :
    ∑ j ∈ J, rankSum F W j ≤ (J.card:ℝ)*a := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=J) (g:=fun _ => a) h)

lemma window_nonneg (F : Finset (Sym2 V)) (J : Finset ℕ) (W : Graph → ℝ)
    (hw : ∀ X, 0 ≤ W X) : 0 ≤ ∑ j ∈ J, rankSum F W j := by
  rw [←window_sum]
  exact Finset.sum_nonneg fun X _ => hw X

theorem two_windows (F : Finset (Sym2 V)) (W : Graph → ℝ)
    (hw : ∀ X, 0 ≤ W X) (g : ℕ) {N δ : ℝ} (hn : 1 ≤ N)
    (lo : ∀ j < g, rankSum F W j ≤ N^(1+δ))
    (hi : ∀ j, g ≤ j → j ≤ 2*g → rankSum F W j ≤ N^(-30:ℝ))
    (small : ((g:ℝ)+1)*N^(-30:ℝ) ≤ 1/2) :
    let x := ∑ j ∈ Finset.range g, rankSum F W j
    let y := ∑ j ∈ Finset.Icc g (2*g), rankSum F W j
    y < 1 ∧
    (1+x)*(∑' n : ℕ, y^n) ≤ (1+g*N^(1+δ))*(∑' n : ℕ, (((g:ℝ)+1)*N^(-30:ℝ))^n) ∧
    (1+g*N^(1+δ))*(∑' n : ℕ, (((g:ℝ)+1)*N^(-30:ℝ))^n) ≤ 2*(1+g*N^(1+δ)) := by
  intro x y
  have p : 0 ≤ x := window_nonneg F _ W hw
  have q : 0 ≤ y := window_nonneg F _ W hw
  have a : x ≤ g*N^(1+δ) := by
    simpa only [Finset.card_range] using window_le F (Finset.range g) W
      (fun j hj => lo j (Finset.mem_range.mp hj))
  have b : y ≤ ((g:ℝ)+1)*N^(-30:ℝ) := by
    have z := window_le F (Finset.Icc g (2*g)) W (fun j hj =>
      hi j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    rw [Nat.card_Icc,show 2*g+1-g = g+1 by omega,Nat.cast_add,Nat.cast_one] at z
    exact z
  refine ⟨by linarith,?_⟩
  have s := geometric p q a b small
  have np : 0 ≤ N := zero_le_one.trans hn
  have yb : y < 1 := by linarith
  refine ⟨?_,s.2⟩
  rw [tsum_geometric_of_lt_one q yb,tsum_geometric_of_lt_one (q.trans b) (by linarith)]
  exact mul_le_mul (by linarith) (by
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)) (by positivity) (by positivity)

end
end CoulombR12.PieceDetails
