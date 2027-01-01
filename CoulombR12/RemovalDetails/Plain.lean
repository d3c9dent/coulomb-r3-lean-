import CoulombR12.RemovalDetails.Account
import CoulombR12.RemovalDetails.Schedule

/-! The unrooted reduction may be chosen with at most (2d−1)₊ deletions and (d−1)₊ restored bridges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RemovalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks
open CoulombR3.Section1 CoulombR3.Section3
attribute [local instance high] Coordinates.Replay.liveEq

open CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Coordinates.Replay
open Coordinates.Range (Branch Mode Order)
open TreeVolume (bridges lost)
open FirstEquality (chords card_chords omitted mem_chords size_tree size_split)
variable {n : ℕ} {H : Full n} {q : Branch H} {J : H.coe.Subgraph}
open Passages Marks Graph Angles Individual Extraction
open CoulombR12.Ordering
open Coordinates.Range (forest_eq)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {k i : ℕ} {b₀ : ℝ} {P : GroupSystem n} {B : VlasovBackground}
  {A : Settings} {w : Coordinates.Range} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {p : Option (Sym2 J.verts)}

theorem plain (a : Assets w B A b₀ k i H hn hc) :
    ∃ q : Branch H, Result w B A k i hn hc .plain q ∧
      q.deleted.length ≤ 2*graphNullity H.coe - 1 ∧
      bridges q ≤ graphNullity H.coe - 1 ∧ bridges q < w.g := by
  obtain ⟨Y,rfl,_,⟨X,d,l,sub,ac,tree,z,b,s⟩,_⟩ := a.reduce
  have sz := sealed_length a.conn.coe a.limits.sub a.limits.mt s
  obtain ⟨c,g,m,u,v,_⟩ := plain_trace a d l sub ac b s
  let q : Branch _ := ⟨c,X⟩
  have r : Result w B A k i hn hc .plain q := ⟨g,u,d,m,tree,v⟩
  have h := account r.sub.1 r.sub.2 r.tree r.eq
  have hd : q.deleted = X := rfl
  rw [hd] at h
  have rank := a.limits.rank
  refine ⟨q,r,sz,?_⟩
  omega

end
end CoulombR12.RemovalDetails
