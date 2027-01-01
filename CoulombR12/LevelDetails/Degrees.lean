import CoulombR3.Section2.PackTree
import CoulombR3.Section2.Packing

/-! Degree inside the truncated ball is unchanged strictly inside, and exactly one at every boundary vertex. -/
open Function
open scoped BigOperators Classical
open CoulombR3
namespace CoulombR12.LevelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {z root x : V} {b : ℕ}
set_option synthInstance.maxSize 8192

def ballV (T : SimpleGraph V) (z : V) (b : ℕ) :=
  univ.filter fun x => T.dist z x ≤ b

def interiorV (T : SimpleGraph V) (z : V) (b : ℕ) :=
  univ.filter fun x => T.dist z x < b

def degree (T : SimpleGraph V) [DecidableRel T.Adj] (z : V) (b : ℕ) (x : V) :=
  ((T.neighborFinset x).filter fun y => y ∈ ballV T z b).card

lemma union (T : SimpleGraph V) (z : V) (b : ℕ) :
    ballV T z b = interiorV T z b ∪ treeLevel T z b := by
  ext x
  simp [ballV,interiorV,treeLevel,le_iff_lt_or_eq]

omit [DecidableEq V] in
lemma separated (T : SimpleGraph V) (z : V) (b : ℕ) :
    Disjoint (interiorV T z b) (treeLevel T z b) := by
  rw [Finset.disjoint_left]
  intro x h u
  exact ((mem_filter.mp h).2).ne ((mem_filter.mp u).2)

lemma full (h : T.IsTree) (hx : x ∈ interiorV T z b) :
    degree T z b x = T.degree x := by
  unfold degree
  rw [Finset.filter_true_of_mem,card_neighborFinset_eq_degree]
  intro y hy
  have a := h.dist_eq_dist_add_one_of_adj z ((T.mem_neighborFinset x y).mp hy)
  have c : T.dist z x < b := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma leaf (h : T.IsTree) (bp : 1 ≤ b) (hx : x ∈ treeLevel T z b) :
    degree T z b x = 1 := by
  have e : T.dist z x = b := (mem_filter.mp hx).2
  have d := exists_unique_treeParent T h z x (by omega)
  obtain ⟨p,hp⟩ := d.exists
  unfold degree
  apply Finset.card_eq_one.mpr
  refine ⟨p,?_⟩
  ext y
  simp only [mem_filter,mem_neighborFinset,ballV,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨hy,a⟩
    have step := h.dist_eq_dist_add_one_of_adj z hy
    exact d.unique ⟨hy,by omega⟩ hp
  · rintro rfl
    exact ⟨hp.1,by have := hp.2;omega⟩

end
end CoulombR12.LevelDetails
