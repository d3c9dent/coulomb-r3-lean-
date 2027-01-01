import CoulombR12.Seeds.Rank

/-! Selection with a prescribed internal root, removal, and rank difference. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

structure Compatible (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (β : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (a₀ : Specification.Route w H) : Prop where
  res : Ordering.Result w B A k a₀.i hn hc a₀.mode a₀.q
  seed : Ordering.SeedInfo w B A β k hn hc a₀.J a₀.cut
  proper : Proper a₀.q.order
  dist : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ a₀.F
  main : ∀ e ∈ a₀.q.order.forest.edgeSet, e ∉ a₀.q.order.R.edgeSet →
    (Moments.matched B A (Scales.params w a₀.i) (edge H hn hc e) ↔ e ∈ a₀.S)

def extra (a₀ : Specification.Route w H) := Specification.delta a₀.q a₀.J a₀.F

def graphOf (a₀ : Specification.Route w H) := a₀.J.map H.hom

lemma Compatible.rank (h : Compatible w B A β k hn hc a₀) :
    Pins.rankH (flags B A.ψ (labels hn hc)) H =
      Extraction.index B A (labels hn hc) (graphOf a₀) + extra a₀ :=
  Specification.excess_eq a₀.tree a₀.held a₀.conn a₀.span a₀.dist
    (fun _ z => (Plain.flag z).trans (h.dist _ z))

lemma outer (a₀ : Specification.Route w H) :
    outside a₀.q a₀.J = Specification.extra a₀.q a₀.J := by
  ext j
  simp only [outside,Specification.extra,omitted,Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem choose (a : Ordering.Assets w B A β k i H hn hc)
    (s : Ordering.SeedInfo w B A β k hn hc J₄ cut) (ξ₀ : J₄.verts)
    (v₁ : Moments.Lane cal A w Λ d M i P) (bound : Ordering.Bounds w cal A k K d n)
    (small : Pins.rankH (flags B A.ψ (labels hn hc)) H < w.g) :
    ∃ a₀ : Specification.Route w H, a₀.i = i ∧ a₀.mode = .specified J₄ ξ₀ cut ∧
      Compatible w B A β k hn hc a₀ := by
  obtain ⟨q,res,len,lk,prop,fix⟩ := Specified.choose a s ξ₀
  let U := H.edgeSet ∩ (flags B A.ψ (labels hn hc) : Set _)
  let Y := {e ∈ H.coe.edgeSet | Moments.matched B A (Scales.params w i) (edge H hn hc e)}
  have f : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ U :=
    fun _ m => ⟨fun u => ⟨m,(Plain.flag m).mpr u⟩,fun u => (Plain.flag m).mp u.2⟩
  obtain ⟨I,η,_,done⟩ := s.done
  have con := (transfer_seed J₄ w.ha done).2.2.2.1
  obtain ⟨_,_,_,_,_,_,stay,_⟩ := res.info
  have h := Specified.intact res s
  have p : Ordering.Permit w B A β k hn hc (.specified J₄ ξ₀ cut) := s
  have e := (rank_eq v₁ bound res p f).1.symm.trans_lt small
  have u : Specification.delta q J₄ U < w.g := by
    have g : ∀ j ∈ H.edgeSet, j ∈ flags B A.ψ (labels hn hc) ↔ j ∈ U :=
      fun _ m => ⟨fun a => ⟨m,a⟩,And.right⟩
    rw [Specification.excess_eq res.tree h con res.sub.2 inter_subset_left g] at small
    exact lt_of_le_of_lt (Nat.le_add_left ..) small
  refine ⟨⟨q,i,U,Y,J₄,ξ₀,cut,res.gen.sound,res.nd,res.eq,res.choice,res.sub.1,res.sub.2,res.tree,
    stay _ _ (.refl _) ξ₀.property,v₁.index,inter_subset_left,fun _ h => h.1,e,u,con,h,lk,len,
    kept v₁ bound res p inter_subset_left f,fix⟩,rfl,rfl,res,s,prop,f,?_⟩
  exact fun _ h _ => ⟨fun m => ⟨edgeSet_mono res.sub.2 (edgeSet_mono res.sub.1 h),m⟩,And.right⟩

end
end CoulombR12.Seeds
