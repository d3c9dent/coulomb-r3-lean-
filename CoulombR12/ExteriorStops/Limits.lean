import CoulombR12.ExteriorDetails.Stopped

/-! On every reached portion the count limits occur at equality. They take priority even at a simultaneous hit of the original vertex set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ExteriorStops
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {m R n j l : ℕ}
    {c ε N α σ T C : ℝ} {r : Rules V} {ret : Bool} {W : FullWalk V (l+1)}
set_option synthInstance.maxSize 8192

def limit (r : Rules V) (ret : Bool) (W : FullWalk V (l+1)) :=
  W.support.edgeSet.ncard = r.n ∨
  ((Set.toFinite W.support.edgeSet).toFinset.filter fun e =>
    e ∈ r.reg ∧ 2 ≤ (Finset.univ.filter fun i => W.edges i = e).card).card = r.M ∨
  (if ret then rankThreshold r.K r.δ (exteriorRank r.F (r.H ⊔ W.support)) ≤ -60
   else r.g ≤ exteriorRank r.F W.support)

theorem hit (q : Ready r R) (h : Reached r ret W) :
    stop r ret W ↔ limit r ret W := by
  obtain ⟨hn,hm,_⟩ := reached_bounds q h
  unfold stop limit
  exact or_congr ⟨le_antisymm hn,Eq.ge⟩ (or_congr ⟨le_antisymm hm,Eq.ge⟩ Iff.rfl)

theorem rank (q : Ready r R) (h : Reached r ret W) :
    (if ret then exteriorRank r.F (r.H ⊔ W.support) else exteriorRank r.F W.support) ≤ R ∧
    W.support.edgeSet.ncard ≤ r.n ∧ (repeats r.reg W).card ≤ r.M ∧
    (ret = true → First r W ∧ Disjoint r.H.edgeSet W.support.edgeSet) := by
  obtain ⟨x,y,z⟩ := reached_bounds q h
  rw [← rank_jump h q.connected] at z
  refine ⟨?_, x, y, ?_⟩
  · cases ret <;> simpa using z
  · rintro rfl
    exact return_trace h

theorem priority (q : Ready r R) (h : Reached r ret W) (k : Kernel V) (s Y : ℝ) :
    leaf r ret k s Y W =
      if limit r ret W then walkWeight k s W * ENNReal.ofReal Y
      else if W.verts 0 ∈ r.H.verts then walkWeight k s W else 0 := by
  unfold leaf
  simp only [hit q h]
  split_ifs <;> simp

theorem tie (q : Ready r R) (h : Reached r ret W) (k : Kernel V) (s Y : ℝ)
    (lim : limit r ret W) (_inside : W.verts 0 ∈ r.H.verts) (d : ℕ) :
    leaf r ret k s Y W = walkWeight k s W * ENNReal.ofReal Y ∧
    stopped r ret k Y (d+1) W s = ENNReal.ofReal Y := by
  rw [priority q h,ite_eq_left lim,stopped,ite_eq_left ((hit q h).mpr lim)]
  exact ⟨rfl,rfl⟩

end
end CoulombR12.ExteriorStops
