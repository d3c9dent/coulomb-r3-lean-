import CoulombR12.TreeDetails.Class

/-! Exact decomposition of the labelled tree mass by its three layer sizes. -/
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

def sizes (c : Colors V) := (pop c 0,pop c 1,pop c 2)

lemma member {h j l : ℕ} (c : Colors V) :
    sizes c = (h,j,l) ↔ pop c = ![h,j,l] := by
  constructor
  · intro e
    simp only [sizes,Prod.mk.injEq] at e
    funext i
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  intro e
  rw [sizes,e]
  rfl

lemma partition (V : Type) [Fintype V] (m : ℕ) (U : ℝ) {L : ℕ}
    (hl : Fintype.card V ≤ L) :
    treeMass V m U =
      ∑ h ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1), ∑ l ∈ Finset.range (L+1),
        batch V m U ![h,j,l] := by
  let A := Finset.range (L+1)
  have small : ∀ c ∈ (Finset.univ : Finset (Colors V)), sizes c ∈ A ×ˢ A ×ˢ A := by
    intro c _
    have := pop_sum c
    simp only [sizes,A,Finset.mem_product,Finset.mem_range]
    omega
  rw [treeMass,←Fintype.sum_fiberwise color]
  change ∑ c : Colors V, contribution m U c = _
  rw [←Finset.sum_fiberwise_of_maps_to small, Finset.sum_product]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_subtype _ (p:=fun c => pop c = ![h,j,l])
    (fun c => by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (member (h:=h) (j:=j) (l:=l) c)) (contribution m U)

end
end CoulombR12.TreeDetails
