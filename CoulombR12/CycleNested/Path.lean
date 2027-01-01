import CoulombR12.CycleRotate.Independent

/-! An internal chord with different endpoints misses at least one extreme vertex of the outer path. -/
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

lemma last (ne : y ≠ x) : stem tree x r y ∈ (treePath _ tree x y).support := by
  let p := treePath _ tree x y
  have e : p.length = D.dist x y := treePath_length ..
  have g := Spread.far_pos tree ne
  have s : p.length-1+1 = p.length := by omega
  have b := Spread.stem_step (tree:=tree) p e s.le
  rw [s,p.getVert_length] at b
  have h : stem tree x r y = stem tree x y y := by rw [Spread.first_stem g,Spread.first_stem g]
  rw [h,b]
  exact p.getVert_mem_support _

lemma inside (a : x ∈ (treePath D tree u v).support) (ne : x ≠ v) :
    D.dist u x < D.dist u v := by
  obtain ⟨i,e,m⟩ := Walk.mem_support_iff_exists_getVert.mp a
  have t := treePath_length D tree u v
  have k := geodesic_getVert_dist D tree u v _ t m
  have l : i ≠ (treePath D tree u v).length := by
    intro h
    rw [h,Walk.getVert_length] at e
    exact ne e.symm
  rw [←e,k]
  omega

lemma tip (a : x ∈ (treePath D tree u v).support) (b : y ∈ (treePath D tree u v).support)
    (m : v ∈ (treePath D tree x y).support) : v = x ∨ v = y := by
  by_contra! t
  have d := inside tree a t.1.symm
  have e := inside tree b t.2.symm
  have l := tree_ball_convex D tree u x y (le_max_left ..) (le_max_right ..) v m
  exact (max_lt d e).not_ge l

lemma different (ne : u ≠ v) (e : s(x,y) ≠ s(u,v))
    (a : x ∈ (treePath D tree u v).support) (b : y ∈ (treePath D tree u v).support) :
    u ∉ (treePath D tree x y).support ∨ v ∉ (treePath D tree x y).support := by
  by_contra! h
  have l := tip tree a b h.2
  have t : ∀ q ∈ (treePath D tree u v).support, q ∈ (treePath D tree v u).support := by
    intro q m
    rw [←treePath_reverse,Walk.support_reverse,List.mem_reverse]
    exact m
  have r := tip tree (t x a) (t y b) h.1
  apply e
  rcases r with r|r <;> rcases l with l|l
  · exact (ne (r.trans l.symm)).elim
  · exact Sym2.eq_iff.mpr (.inl ⟨r.symm,l.symm⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨l.symm,r.symm⟩)
  exact (ne (r.trans l.symm)).elim

end
end CoulombR12.CycleNested
