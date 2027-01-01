import CoulombR12.RemovalDetails.Core
import CoulombR12.RemovalDetails.Locked
import CoulombR12.Seeds.Choice

/-! Pass the sharp deletion inequality through root locking, ordering and marking on the same admissible route. -/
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
open Specification (Lengths)
open Coordinates.Range (LocalLock)
open Successive (Proper orderly)
open PinMoment (edge)
open Seeds (Compatible)
variable {β d M K : ℝ} {cal : Calibration B} {Λ : Finset ℝ}
  {J₄ : H.coe.Subgraph} {cut : Option (Sym2 J₄.verts)}

theorem reorder (a : Ordering.Assets w B A β k i H hn hc)
    (s : Ordering.SeedInfo w B A β k hn hc J₄ cut) (ξ : J₄.verts) :
    ∃ q, Ordering.Result w B A k i hn hc (.specified J₄ ξ cut) q ∧
      Lengths q J₄ ∧ LocalLock q.order J₄ ∧ Proper q.order ∧
      (graphNullity J₄.coe = 0 → q.order.z ξ.val = ξ.val) ∧
      q.order.π.core.card ≤ 2*graphNullity J₄.coe - 1 := by
  obtain ⟨q,r,c,b,l,d⟩ := locked a s ξ
  refine ⟨orderly q,Successive.result r,Specified.lengths c,
    Specified.retain r.gen l,Successive.proper _,d,?_⟩
  simpa only [orderly,Successive.core] using b

theorem compatible (a : Ordering.Assets w B A β k i H hn hc)
    (s : Ordering.SeedInfo w B A β k hn hc J₄ cut) (ξ₀ : J₄.verts)
    (v₁ : Moments.Lane cal A w Λ d M i P) (bound : Ordering.Bounds w cal A k K d n)
    (small : Pins.rankH (flags B A.ψ (labels hn hc)) H < w.g) :
    ∃ a₀ : Specification.Route w H, a₀.i = i ∧ a₀.mode = .specified J₄ ξ₀ cut ∧
      Compatible w B A β k hn hc a₀ ∧ Sharp a₀ := by
  obtain ⟨q,res,len,lk,prop,fix,lim⟩ := reorder a s ξ₀
  let U := H.edgeSet ∩ (flags B A.ψ (labels hn hc) : Set _)
  let Y := {e ∈ H.coe.edgeSet | Moments.matched B A (Scales.params w i) (edge H hn hc e)}
  have f : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ U :=
    fun _ m => ⟨fun u => ⟨m,(Plain.flag m).mpr u⟩,fun u => (Plain.flag m).mp u.2⟩
  obtain ⟨I,η,_,done⟩ := s.done
  have con := (transfer_seed J₄ w.ha done).2.2.2.1
  obtain ⟨_,_,_,_,_,_,stay,_⟩ := res.info
  have h := Specified.intact res s
  have p : Ordering.Permit w B A β k hn hc (.specified J₄ ξ₀ cut) := s
  have e := (Seeds.rank_eq v₁ bound res p f).1.symm.trans_lt small
  have u : Specification.delta q J₄ U < w.g := by
    have g : ∀ j ∈ H.edgeSet, j ∈ flags B A.ψ (labels hn hc) ↔ j ∈ U :=
      fun _ m => ⟨fun a => ⟨m,a⟩,And.right⟩
    rw [Specification.excess_eq res.tree h con res.sub.2 inter_subset_left g] at small
    exact lt_of_le_of_lt (Nat.le_add_left ..) small
  refine ⟨⟨q,i,U,Y,J₄,ξ₀,cut,res.gen.sound,res.nd,res.eq,res.choice,res.sub.1,res.sub.2,res.tree,
    stay _ _ (.refl _) ξ₀.property,v₁.index,inter_subset_left,fun _ h => h.1,e,u,con,h,lk,len,
    Seeds.kept v₁ bound res p inter_subset_left f,fix⟩,rfl,rfl,⟨res,s,prop,f,?_⟩,lim⟩
  exact fun _ h _ => ⟨fun m => ⟨edgeSet_mono res.sub.2 (edgeSet_mono res.sub.1 h),m⟩,And.right⟩

end
end CoulombR12.RemovalDetails
