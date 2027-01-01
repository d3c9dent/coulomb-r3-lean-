import CoulombR12.CycleNested.Path

/-! Membership of vertices and edges of an internal path in a fundamental circuit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleNested
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph
open Spread (Loop skim skim_m roundTrip Layout stem ringOf line ring_mk)
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
    {x y z u v i j r : V} {l : 2 ≤ D.dist u v}
    (tree : D.IsTree)

def locus (tree : D.IsTree) (u v : V) := (treePath D tree u v).support.toFinset

lemma parent (m : y ∈ locus tree u v) (b : x ∈ locus tree u v) (d : y ≠ x) :
    stem tree x r y ∈ locus tree u v := by
  apply List.mem_toFinset.mpr
  exact rough_treePath_convex D tree (List.mem_toFinset.mp b) (List.mem_toFinset.mp m)
    (last tree d)

lemma ends (m : s(x,y) ∈ ringOf tree s(u,v)) : x ∈ locus tree u v ∧ y ∈ locus tree u v := by
  rw [ring_mk] at m
  unfold locus
  simp only [List.mem_toFinset]
  let p := treePath D tree u v
  rcases Finset.mem_insert.mp m with e|e
  · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p.start_mem_support,p.end_mem_support⟩
    exact ⟨p.end_mem_support,p.start_mem_support⟩
  exact ⟨p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp e),
    p.snd_mem_support_of_mem_edges (List.mem_toFinset.mp e)⟩

lemma internal (l : 2 ≤ D.dist u v) (m : x ∈ locus tree u v) (b : y ∈ locus tree u v)
    (e : D.Adj x y) : s(x,y) ∈ ringOf tree s(u,v) := by
  apply (Spread.in_rim (l:=l)).mpr
  rcases tree.dist_eq_dist_add_one_of_adj u e with p|p
  · exact ⟨x,m,by rw [line,(Spread.stem_unique tree u v e p).2]⟩
  exact ⟨y,b,by rw [line,(Spread.stem_unique tree u v e.symm p).2,Sym2.eq_swap]⟩

lemma segment (l : 2 ≤ D.dist u v) (m : x ∈ locus tree u v) (b : y ∈ locus tree u v)
    {e : Sym2 V} (t : e ∈ (treePath D tree x y).edges) : e ∈ ringOf tree s(u,v) := by
  induction e using Sym2.ind with
  | _ i j =>
    have a := rough_treePath_convex D tree (List.mem_toFinset.mp m) (List.mem_toFinset.mp b)
    exact internal tree l
      (List.mem_toFinset.mpr (a ((treePath D tree x y).fst_mem_support_of_mem_edges t)))
      (List.mem_toFinset.mpr (a ((treePath D tree x y).snd_mem_support_of_mem_edges t)))
      ((treePath D tree x y).edges_subset_edgeSet t)

lemma strict (ne : u ≠ v) (e : s(x,y) ≠ s(u,v)) (a : x ∈ locus tree u v)
    (b : y ∈ locus tree u v) : u ∉ locus tree x y ∨ v ∉ locus tree x y := by
  simpa only [locus,List.mem_toFinset] using different tree ne e
    (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)

end
end CoulombR12.CycleNested
