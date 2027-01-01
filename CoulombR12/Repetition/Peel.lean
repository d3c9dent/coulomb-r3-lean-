import CoulombR12.Repetition.Cells

/-! Delete the farthest extra occurrence. Charge the cell factor only if this is the last extra occurrence in the cell. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Repetition
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
variable {V : Type*} {E : Type*} {J : ℕ} {s : ℝ}
namespace Cells
variable (c : Cells E J)

lemma peel (A B : List (ℝ × E × Bool)) (p : ℝ × E × Bool) (F : Finset (E × Fin J))
    (sort : ((A ++ p :: B).map Prod.fst).Pairwise (· ≤ ·))
    (pm : c.key p ∈ F)
    (avail : ∀ q ∈ A ++ B, q.2.2 = false → c.key q ∈ F)
    (farthest : ∀ q ∈ A ++ B, q.2.2 = false → c.deviation q ≤ c.deviation p)
    (kept : ∃ q ∈ A ++ B, |q.1 - c.pivot p.2.1| ≤ |p.1 - c.pivot p.2.1|) :
    ∃ (F' : Finset (E × Fin J)) (a : ℝ),
      (∀ q ∈ A ++ B, q.2.2 = false → c.key q ∈ F') ∧ 0 ≤ a ∧ c.charge F = a*c.charge F' ∧
      orderedGapProd ((A ++ p :: B).map Prod.fst) ≤
        2*(a*c.radius p.2.1 p.1) * orderedGapProd ((A ++ B).map Prod.fst) := by
  have step (q : ℝ × E × Bool) (m : q ∈ A ++ B) (z : ℝ) (v : |q.1 - z| ≤ |p.1 - z|) :
      orderedGapProd ((A ++ p :: B).map Prod.fst) ≤
        2*|p.1 - z| * orderedGapProd ((A ++ B).map Prod.fst) := by
    have h : (A.map Prod.fst ++ p.1 :: B.map Prod.fst).Pairwise (· ≤ ·) := by
      simpa only [List.map_append,List.map_cons] using sort
    have hq : q.1 ∈ A.map Prod.fst ++ B.map Prod.fst := by
      rw [← List.map_append]
      exact List.mem_map_of_mem m
    simpa only [List.map_append,List.map_cons] using orderedGapProd_delete_one_le h hq v
  by_cases h : ∃ q ∈ A ++ B, q.2.2 = false ∧ c.key p = c.key q
  · obtain ⟨q,m,g,e⟩ := h
    refine ⟨F,1,avail,zero_le_one,(one_mul _).symm,?_⟩
    rw [one_mul]
    exact (step q m _ (c.same e (farthest q m g))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.local_le ..) (by norm_num))
        (orderedGapProd_nonneg _))
  refine ⟨F.erase (c.key p),c.factor p.2.1,?_,zero_le_one.trans (c.floor _),?_,?_⟩
  · intro q m n
    exact Finset.mem_erase.mpr ⟨fun e => h ⟨q,m,n,e.symm⟩,avail q m n⟩
  · exact (Finset.mul_prod_erase F (fun i => c.factor i.1) pm).symm
  obtain ⟨q,m,e⟩ := kept
  exact (step q m _ e).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.far_le ..) (by norm_num))
      (orderedGapProd_nonneg _))

end Cells

end
end CoulombR12.Repetition
