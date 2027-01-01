import CoulombR12.TreeDetails.Terminal

/-! Degree sum for the twice-pruned core, including the singleton convention. Positive probability controls the excess. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

def excess (D : SimpleGraph V) (v : V) := subDeg (core D) v - 2

lemma indicator_sum (s : Finset V) :
    (∑ v : V, if v ∈ s then (1:ℕ) else 0) = s.card := by simp

lemma degree (D : SimpleGraph V) (v : V) :
    subDeg (core D) v ≤ (if v ∈ nodes (core D) then 1 else 0) +
      (if v ∈ comparisons D then 1 else 0) + 2 * excess D v := by
  by_cases hv : v ∈ (core D).verts
  · simp only [comparisons,Finset.mem_filter,Finset.mem_univ,true_and,in_nodes,hv,
      ite_true,excess]
    split <;> omega
  rw [subDeg_eq_zero_of_not_mem _ hv]
  exact Nat.zero_le _

theorem branches (tr : D.IsTree) :
    height D - (comparisons D).card ≤ 2+2*∑ v, excess D v := by
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => degree D v)
  rw [Diagonal.degree_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    indicator_sum,indicator_sum,←Finset.mul_sum] at q
  have e := core_edges tr
  unfold height
  omega

lemma excess_le (a : Tags D m) (v : V) :
    (excess D v:ℝ) ≤ vertexVariation (tagged D a) v := by
  by_cases d : 3 ≤ subDeg (core D) v
  · have dv : vertexVariation (tagged D a) v = (subDeg (core D) v:ℝ) - 2 :=
      ite_eq_left d
    rw [dv,excess,Nat.cast_sub (by omega : 2 ≤ subDeg (core D) v)]
    norm_num
  rw [excess, Nat.sub_eq_zero_of_le (by omega : subDeg (core D) v ≤ 2), Nat.cast_zero]
  exact vertexVariation_nonneg _ _

theorem deficit (D : SimpleGraph V) (hp : 0 < prob D m U) :
    (∑ v, excess D v : ℕ) ≤ U := by
  have ne : (feasible D m U).Nonempty := by
    by_contra! e
    simp [prob,e] at hp
  obtain ⟨a,ha⟩ := ne
  rw [Nat.cast_sum]
  exact (Finset.sum_le_sum (fun v _ => excess_le a v)).trans (Finset.mem_filter.mp ha).2

end
end CoulombR12.TreeDetails
