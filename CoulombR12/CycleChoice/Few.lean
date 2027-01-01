import CoulombR12.CycleExtra.Both
import CoulombR3.Section3.JoinedChoose

/-! Two dates in a proper subpath remain close for every choice of the closing date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleChoice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph
open Spread (Loop skim skim_m roundTrip Layout stem ringOf line ring_mk)
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
    {x y z u v i j r : V} {l : 2 ≤ D.dist u v}
    (tree : D.IsTree)
open CycleNested (locus strict segment)
open Spread (in_rim line_start exceeds)
variable {w : Sym2 V → ℝ} {L : ℝ} {h : Layout D I} {Y : TreeVolume.Config I}

lemma longer (len : 2 ≤ D.dist x y) (ne : u ≠ v) (e : s(x,y) ≠ s(u,v))
    (a : x ∈ locus tree u v) (b : y ∈ locus tree u v) : 4 ≤ (locus tree u v).card := by
  have sub : locus tree x y ⊆ locus tree u v := by
    intro z m
    exact List.mem_toFinset.mpr (rough_treePath_convex D tree
      (List.mem_toFinset.mp a) (List.mem_toFinset.mp b) (List.mem_toFinset.mp m))
  have proper : locus tree x y ⊂ locus tree u v := by
    refine ⟨sub,fun p => ?_⟩
    rcases strict tree ne e a b with t|t
    · exact t (p (List.mem_toFinset.mpr (treePath D tree u v).start_mem_support))
    exact t (p (List.mem_toFinset.mpr (treePath D tree u v).end_mem_support))
  have size : 3 ≤ (locus tree x y).card := by
    rw [locus,List.toFinset_card_of_nodup (treePath_isPath _ _ _ _).support_nodup,
      Walk.length_support,treePath_length]
    omega
  exact lt_of_le_of_lt size (Finset.card_lt_card proper)

lemma several (len : 2 ≤ D.dist x y) :
    ∃ e ∈ (treePath D tree x y).edges, ∃ f ∈ (treePath D tree x y).edges, e ≠ f := by
  have s : 1 < (treePath D tree x y).edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup (treePath_isPath _ _ _ _).isTrail.edges_nodup,
      Walk.length_edges,treePath_length]
    exact len
  simpa only [List.mem_toFinset] using Finset.one_lt_card.mp s

lemma fixed (off : ¬ D.Adj u v) (len : 2 ≤ D.dist u v)
    (a : x ∈ locus h.tree u v) (b : y ∈ locus h.tree u v)
    (dt : ∀ z, (Y.1 z).1 = w (h.edge z)) {e : Sym2 V}
    (m : e ∈ (treePath D h.tree x y).edges) :
    ∃ z : (roundTrip h.tree u v len).rim, e = line h.tree u v z ∧
      ∀ s, CycleVisit.frame h Y u v s z = w e := by
  obtain ⟨z,k,rfl⟩ := (in_rim (l:=len)).mp (segment h.tree len a b m)
  have d : z ≠ u := by
    rintro rfl
    rw [line_start] at m
    exact off ((treePath D h.tree x y).edges_subset_edgeSet m)
  refine ⟨⟨z,k⟩,rfl,fun s => ?_⟩
  change h.series u v Y s z = _
  rw [←Layout.at_line dt]
  simp [Layout.series,Layout.extend,d]

lemma near (off : ¬ D.Adj u v) (len : 2 ≤ D.dist u v) (other : 2 ≤ D.dist x y)
    (a : x ∈ locus h.tree u v) (b : y ∈ locus h.tree u v)
    (dt : ∀ z, (Y.1 z).1 = w (h.edge z)) (cap : Spread.width h.tree w s(x,y) ≤ L) :
    ∃ i j : (roundTrip h.tree u v len).rim, i ≠ j ∧
      ∀ s, |CycleVisit.frame h Y u v s i - CycleVisit.frame h Y u v s j| ≤ L := by
  obtain ⟨e,m,f,p,ne⟩ := several h.tree other
  obtain ⟨i,q,d⟩ := fixed off len a b dt m
  obtain ⟨j,q',d'⟩ := fixed off len a b dt p
  refine ⟨i,j,fun eq => ne (q.trans (eq.symm ▸ q'.symm)),fun s => ?_⟩
  rw [d,d']
  apply le_trans _ cap
  apply exceeds
  · rw [ring_mk]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr m)
  rw [ring_mk]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr p)

end
end CoulombR12.CycleChoice
