import CoulombR12.MaximalForest.Majorize
import CoulombR3.Section2.ReduceSparse

/-! The priority of every chord implies that the selected forest preserves all connections above every weight threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MaximalForest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
set_option synthInstance.maxSize 8192

variable {V : Type} [Fintype V] {D M : SimpleGraph V}
    {B T U : Finset (Live D M)} {w : Sym2 V → ℝ}
local instance (priority := high) localEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

def above (w : Sym2 V → ℝ) (B : Finset (Live D M)) (x : ℝ) :=
  B.filter fun f => x ≤ w f.val

lemma to_forest {e : Live D M} (hc : Chords B T w) (he : e ∈ B)
    {x : ℝ} (h : x ≤ w e.val) :
    (liftGraph (above w T x)).Reachable (ends e.val).1 (ends e.val).2 := by
  by_cases ht : e ∈ T
  · have a : (liftGraph (above w T x)).Adj (ends e.val).1 (ends e.val).2 := by
      rw [← mem_edgeSet,ends_eq,lift_mem]
      exact Finset.mem_filter.mpr ⟨ht,h⟩
    exact a.reachable
  obtain ⟨_,p,_,hp⟩ := hc e (Finset.mem_sdiff.mpr ⟨he,ht⟩)
  apply Reachable.symm
  refine ⟨p.transfer _ ?_⟩
  intro f hf
  obtain ⟨mem,le⟩ := hp f hf
  rw [liftGraph,edgeSet_sup,edgeSet_fromEdgeSet] at mem
  rcases mem with g | ⟨⟨a,ha,rfl⟩,_⟩
  · exact edgeSet_mono (show M ≤ liftGraph (above w T x) from le_sup_left) g
  · exact (lift_mem _ a).mpr (Finset.mem_filter.mpr ⟨ha,h.trans le⟩)

lemma connected_above (hc : Chords B T w) (sub : U ⊆ B) (x : ℝ) {p q : V}
    (h : (liftGraph (above w U x)).Reachable p q) :
    (liftGraph (above w T x)).Reachable p q := by
  obtain ⟨l⟩ := h
  induction l with
  | nil => exact Reachable.rfl
  | @cons a b c v l ih =>
    apply Reachable.trans _ ih
    rw [liftGraph,sup_adj,fromEdgeSet_adj] at v
    rcases v with h|⟨⟨e,he,eq⟩,_⟩
    · exact h.reachable.mono le_sup_left
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    have r := to_forest hc (sub he) hx
    have u := (ends_eq e.val).trans eq
    rcases Sym2.eq_iff.mp u with ⟨i,j⟩|⟨i,j⟩
    · rwa [i,j] at r
    · rw [i,j] at r
      exact r.symm

end
end CoulombR12.MaximalForest
