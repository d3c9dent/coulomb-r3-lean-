import CoulombR12.RemovalDetails.Account
import CoulombR12.RemovalDetails.Schedule

/-! Keep the deletion bound when passing to the specified rooted instructions, including any prescribed removal. -/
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

theorem specified (a₁ : Assets w B A b₀ k i H hn hc)
    (s : SeedInfo w B A b₀ k hn hc J p) (o : J.verts) :
    ∃ q : Branch H, Result w B A k i hn hc (.specified J o p) q ∧
      q.deleted.length ≤ 2*graphNullity H.coe ∧
      bridges q ≤ graphNullity H.coe ∧ Specification.insideCost q J < w.g := by
  obtain ⟨X,Y,P₀,j,js,_,ac,_,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := seed_result a₁ s o
  have log : PairedLog J (blk w B A H hn hc i) o P₀ X Y p (cost B A H hn hc)
      (Moments.times B A H hn hc) P.N (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  obtain ⟨c,g,eq,m,root,pj,x,y⟩ := seed_order a₁ s sub tree ori sz bound log
  let q : Branch H := ⟨c,removals J X Y⟩
  have r : Result w B A k i hn hc (.specified J o p) q := by
    have e : c.forest = leftOver J X Y := forest_eq _ eq
    refine ⟨g,m,nd,eq,restore,X,Y,rfl,x,y,res,?_,?_,long,ask,?_⟩
    · dsimp only [q]
      rw [e,root]
      exact stay
    · dsimp only [q]
      rw [e]
      exact path
    intro u r
    obtain ⟨x,l,m,b,_⟩ := least u r
    exact ⟨x.val,l,m,b⟩
  have h := account r.sub.1 r.sub.2 r.tree r.eq
  have b : bridges q ≤ graphNullity H.coe := by
    have l : q.deleted.length ≤ 2*graphNullity H.coe := sz
    omega
  exact ⟨q,r,sz,b,lt_of_le_of_lt ((inside J q).trans b) a₁.limits.rank⟩

end
end CoulombR12.RemovalDetails
