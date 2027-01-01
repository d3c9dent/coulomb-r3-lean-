import CoulombR12.Plain.Dense

/-! The chord and every edge on the free tree path lie on the same cycle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Plain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

lemma in_path {V : Type} {G : SimpleGraph V} {i j x y : V}
    (ac : G.IsAcyclic) (p : G.Walk x y) (a₀ : G.Adj i j)
    (u : i ∈ p.support) (v : j ∈ p.support) : s(i,j) ∈ p.edges := by
  by_contra k
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac a₀)
  have sub : ∀ e ∈ p.edges, e ∈ (G.deleteEdges {s(i,j)}).edgeSet := by
    intro e m
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet m,fun z => k ((Set.mem_singleton_iff.mp z) ▸ m)⟩
  exact Walk.reachable_of_mem_support (w:=p.transfer _ sub)
    (by rwa [Walk.support_transfer]) (by rwa [Walk.support_transfer])

lemma paths_eq {V : Type} {G G' : SimpleGraph V} (h : G = G') (u : G.IsTree)
    (v : G'.IsTree) (x y : V) :
    (treePath G u x y).support = (treePath G' v x y).support := by subst G; rfl

lemma free_cycle (loc : Placed B₁ q₀ ξ) (tree : q₀.tree.IsTree) (span : q₀.tree ≤ H.coe)
    (away : Away α ξ) (m : s(x,y) ∈ chords q₀) (j : Ed q₀)
    (f : B₁.free s(x,y) (α.child j)) : j.val ∈ cyclic H.coe := by
  obtain ⟨u,v⟩ := FirstEquality.mem_chords.mp m
  have a₁ : H.coe.Adj x y := u
  have i : α.child j ∈ B₁.inside s(x,y) := f.1
  have t : α.father j ∈ B₁.inside s(x,y) := B₁.inside_parent (loc.branch away j) f
  apply (FirstEquality.chord_loop span tree a₁ v).2
  simp only [CoulombR12.Route.Frame.inside,chordCycleVerts,Sym2.lift_mk,List.mem_toFinset] at i t
  rw [paths_eq loc.graph B₁.tree tree x y] at i t
  rw [α.names]
  exact in_path tree.isAcyclic _ (Successive.down away j).1.symm i t

variable (a₁ : Compatible w F.base A k hn hc a₀) (s : Dates.Ready cal₀ A w.p Λ d M P)
    (l : Room w A) (p : Dense w F.base A H hn hc)
    (loc : Placed B₁ a₀.q a₀.x) (bound : Ordering.Bounds w cal₀ A k K d n)
    (v₁ : Moments.Lane cal₀ A w Λ d M a₀.i P)

set_option maxHeartbeats 520000 in
include a₁ p l loc v₁ bound in
lemma chord (m : s(x,y) ∈ chords a₀.q) :
    Chord F A hn hc B₁ Subtype.val x y := by
  obtain ⟨u,h⟩ := FirstEquality.mem_chords.mp m
  have adj : H.coe.Adj x y := u
  have z : ¬Marks.marked F.base A.ψ (edge H hn hc s(x,y)) := by
    intro b
    have ok : Ordering.Permit w F.base A 0 k hn hc (.plain (H:=H)) := trivial
    exact h (Ordering.survives (j₀:=s(x,y)) v₁ bound a₁.res ok u b).2
  refine ⟨adj.ne,by rw [loc.graph]; exact h,?_⟩
  have cyc : s(x,y) ∈ cyclic H.coe :=
    (FirstEquality.chord_loop (q:=a₀.q) a₀.span a₀.tree adj h).1
  have r := p.weight (e:=s(x,y)) v₁.data l cyc z
  exact r

include a₁ p l loc s in
lemma path (m : s(x,y) ∈ chords a₀.q) (j : Ed a₀.q)
    (f : B₁.free s(x,y) (a₀.turn.child j)) :
    Volume.tagged a₀.F a₀.q j ∨ (n:ℝ)^(-Monitor.α₀) ≤
      ForceTree.weight F A hn hc (a₀.turn.child j).val (a₀.turn.father j).val := by
  apply or_iff_not_imp_left.mpr
  intro e
  have off := mt (a₁.dist _ (mem_label a₀.span j)).mp e
  have u := p.weight s l (free_cycle loc a₀.tree a₀.span a₀.away m j f) off
  rw [a₀.turn.names] at u
  exact u

end
end CoulombR12.Plain
