import CoulombR12.TreeDetails.Signs

/-! Peeling a terminal comparison counts assignments of the original edge stamps, including the unconstrained ones. -/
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

def hit (S : Finset V) (k : ℕ) (a : Tags D m) : ℝ :=
  one (∑ v ∈ S, diff a v) k

def count (D : SimpleGraph V) (m : ℕ) (S : Finset V) (k : ℕ) :=
  ∑ a : Tags D m, hit S k a

lemma erase (hm : 0 < m) (a : Tags D m) {x u v : V} {S : Finset V}
    (hx : x ∈ S) (hu : u ∉ S) (uv : u ≠ v) (eq : subNhd (core D) x = {u,v})
    (e : D.edgeSet) (ee : e.val = s(x,u)) (k : ℕ) :
    ∑ j : Fin m, hit S k (update a e j) ≤
      2 * ∑ l ∈ Finset.range (k+1), hit (S.erase x) l a := by
  obtain ⟨i,hi⟩ := terminal hm a uv eq e ee
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    (choices i (∑ y ∈ S.erase x, diff a y) k)
  intro j _
  unfold hit
  rw [← Finset.add_sum_erase _ _ hx,hi]
  congr 2
  refine Finset.sum_congr rfl (fun y hy => ?_)
  obtain ⟨yx,ys⟩ := Finset.mem_erase.mp hy
  unfold diff
  rw [unaffected a e ee j yx (by rintro rfl; exact hu ys)]

theorem peel (hm : 0 < m) {x u v : V} {S : Finset V}
    (hx : x ∈ S) (hu : u ∉ S) (uv : u ≠ v) (eq : subNhd (core D) x = {u,v}) (k : ℕ) :
    (m:ℝ) * count D m S k ≤ 2 * ∑ l ∈ Finset.range (k+1), count D m (S.erase x) l := by
  have au : D.Adj x u := (doublePrune_le (graph D)).2
    (show (core D).Adj x u from (Finset.mem_filter.mp
      (show u ∈ subNhd (core D) x by simp [eq])).2)
  let e : D.edgeSet := ⟨s(x,u),au⟩
  unfold count
  rw [← resample_sum e]
  refine (Finset.sum_le_sum (fun a _ => erase hm a hx hu uv eq e rfl k)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]

end
end CoulombR12.TreeDetails
