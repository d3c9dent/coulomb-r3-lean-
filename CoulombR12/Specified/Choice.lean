import CoulombR12.Specified.Local

/-! Sharp inside and outside counts and the choice of root for a specified tree. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ordering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Extraction
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section3.PinMoment (edge)
open Coordinates Coordinates.Replay Coordinates.Tree
open Coordinates.Range (Order forest_eq Mode Given Branch eight)
variable {n g k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ}
    {F : FlowData a T} {x₀ : Section4.Marginal.Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}
    {J : H.coe.Subgraph} {c : Order H} {X : List (Sym2 H.verts)}
    {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

variable (a₁ : Assets w B A b₀ k i H hn hc) (s : SeedInfo w B A b₀ k hn hc J p)
open Coordinates.Range (LocalLock)
open Specification (Lengths core_inside)
open SimpleGraph (deleteEdges_le deleteEdges_adj)

open Specification (inner_length outer_length)
open Reduction
variable {cut : Option (Sym2 J.verts)}
  (h : Assets w B A b₀ k i H hn hc) (s₁ : SeedInfo w B A b₀ k hn hc J cut)
section
include h s₁

lemma internal_count {Y : List (Sym2 J.verts)} (u : ScheduledInternal J.coe
    (inside J (blk w B A H hn hc i)) (cost B A H hn hc ∘ embedEdge J)
      (Pruning.low w i P.N) (Pruning.high w i P.N) j cut Y) (v : graphNullity J.coe ≤ 1) :
    (lift Subtype.val Y).card ≤ graphNullity J.coe := by
  obtain ⟨_,d⟩ := seed_end h s₁ ⊥
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  refine inner_length d.split.connected.coe d.split.subgraph
    (fun x y z a b => Subtype.ext (h.limits.mt x.val y.val z.val a b)) u ?_ v
  intro e t
  refine ⟨(s₁.ask e t).1,fun b => (s₁.ask e t).2.1 ?_⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have d : (blk w B A H hn hc i).Adj x.val y.val := b
    rw [blk,Pruning.pairs,deleteEdges_adj] at d
    exact (not_not.mp d.2).1

lemma external_count {X Y : List (Sym2 H.verts)} (ξ : J.verts)
    (ac : (J.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (log : let D := trim H.coe J.spanningCoe Y
           let R := shell J (blk w B A H hn hc i) Y
           ∃ S Q, firstPrune D R ξ.val S Q ∧
             Schedule D R (some (R.connectedComponentMk ξ.val))
               (priority R (cost B A H hn hc)) (Pruning.low w i P.N) (Pruning.high w i P.N) 0 S X j) :
    X.toFinset.card + 2*graphNullity J.coe ≤ 2*graphNullity H.coe := by
  have sub : (blk w B A H hn hc i).deleteEdges J.edgeSet ≤ blk w B A H hn hc i := deleteEdges_le _
  obtain ⟨_,d⟩ := seed_end h s₁ ⊥
  refine (Nat.add_le_add_right (List.toFinset_card_le X) _).trans
    (outer_length h.conn.coe d.split.connected ξ (sub.trans h.limits.sub)
      (fun x y z a b => h.limits.mt x y z (sub a) (sub b)) ?_ Y ac log)
  intro x y a m
  rw [deleteEdges_adj] at a
  exact a.2 (d.split.sep _ _ a.1 m)

end

theorem locked_result (a₁ : Assets w B A b₀ k i H hn hc)
    (s₁ : SeedInfo w B A b₀ k hn hc J cut) (ξ : J.verts) :
    ∃ q : Branch H, Result w B A k i hn hc (.specified J ξ cut) q ∧ Lengths q J ∧ LocalLock q.order J ∧
      (graphNullity J.coe = 0 → q.order.z ξ.val = ξ.val) := by
  obtain ⟨X,Y,P₀,j,js,pat,ac,ext,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := seed_result a₁ s₁ ξ
  have log : PairedLog J (blk w B A H hn hc i) ξ P₀ X Y cut (cost B A H hn hc)
      (Moments.times B A H hn hc) P.N (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  have picked : ∃ c : Order H, Generated w B A k i hn hc c ∧
      c.π.omitted = (removals J X Y).toFinset ∧ c.π.middle = cut.map (embedEdge J) ∧
      (∀ x, z x ∈ J.verts → c.z x ∈ J.verts) ∧
      covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧ LocalLock c J ∧
      (graphNullity J.coe = 0 → c.z ξ.val = ξ.val) := by
    by_cases rank : graphNullity J.coe = 0
    · have empty : lift Subtype.val Y = ∅ := Finset.card_eq_zero.mp
        (Nat.eq_zero_of_le_zero ((internal_count a₁ s₁ pat (by omega)).trans rank.le))
      have nil : Y = [] := by
        by_contra h
        obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil Y h
        have t : embedEdge J e ∈ lift Subtype.val Y :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,m,rfl⟩)
        simp [empty] at t
      have mid : cut = none := by
        cases cut with
        | none => rfl
        | some e =>
          obtain ⟨_,t,_⟩ := ins
          rw [nil] at t
          contradiction
      obtain ⟨c,g,eq,m,root,_,x,y,lk⟩ := seed_order_center a₁ s₁ nil mid sub tree ori sz bound log
      refine ⟨c,g,eq,m,?_,x,y,lk,?_⟩
      · intro a h
        rw [root,shiftBase,ite_eq_left h]
        exact ξ.2
      intro _
      rw [root,shiftBase,ite_eq_left (stay _ _ (.refl _) ξ.2)]
    obtain ⟨c,g,eq,m,root,_,x,y,lk⟩ := seed_order_locked a₁ s₁ sub tree ori sz bound log
    exact ⟨c,g,eq,m,fun a h => root.symm ▸ h,x,y,lk,fun b => (rank b).elim⟩
  obtain ⟨c,g,eq,m,root,x,y,lk,fix⟩ := picked

  have l : c.forest = leftOver J X Y := forest_eq _ eq
  unfold leftOver removals at l
  rw [←l] at stay path
  refine ⟨⟨c,removals J X Y⟩,⟨g,m,nd,eq,restore,X,Y,rfl,x,y,res,?_,path,long,ask,?_⟩,?_,lk,fix⟩
  · change ∀ x y, c.forest.Reachable x y → y ∈ J.verts → c.z x ∈ J.verts
    exact fun x y h t => root _ (stay _ _ h t)
  · intro t rank
    obtain ⟨f,l,m,b,_⟩ := least t rank
    exact ⟨f.val,l,m,b⟩
  constructor <;> dsimp only
  · rw [x];exact external_count a₁ s₁ ξ ac ext
  · rw [y];exact internal_count a₁ s₁ pat
  · rw [x];exact fun e m => off e (List.mem_toFinset.mp m)
  · rw [y];exact core_inside pat s₁.pr

end
end CoulombR12.Ordering
