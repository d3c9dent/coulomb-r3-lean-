import CoulombR12.CycleDates.Swap

/-! Recover the unmarked certificate and the side of the prescribed deletion on each reading. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}

variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ (PairStage.debt w A) μ₁)
    (growth : Seeds.Growth w D Z β η k n) (tests : Pruning.Tests w β k)
    (zp : 0 ≤ A.ζ)
variable (z : Entry obs cal ε η k a₀)
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)

def Clear (F : FlowData a σ) (A : Graph.Settings) (a₀ : Specification.Route w H)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ i ∈ (graphOf a₀).edgeSet, ¬Marks.marked F.base A.ψ (labels hn hc i)

def Rule (F : FlowData a σ) (A : Graph.Settings) (a₀ : Specification.Route w H)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (o : Bool) :=
  ∀ e, a₀.cut = some e → e ∈ cyclic a₀.J.coe ∧
    Insertion.chosen F.base A w (edge H hn hc (embedEdge a₀.J e)) o

lemma edge_eq {J₁ : H.coe.Subgraph} (e : Sym2 J₁.verts) :
    edge H hn hc (embedEdge J₁ e) = labels hn hc (onEdges J₁ e) := by
  rw [Spread.onEdges_eq]
  rfl

lemma ring {J₁ : H.coe.Subgraph} {e : Sym2 J₁.verts} (h : e ∈ cyclic J₁.coe) :
    onEdges J₁ e ∈ (J₁.map H.hom).edgeSet := by
  rw [Spread.onEdges_eq,Subgraph.edgeSet_map]
  have y : e ∈ J₁.coe.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h).1
  refine ⟨embedEdge J₁ e,?_,rfl⟩
  induction e using Sym2.inductionOn with | _ i j => exact y

include z in
lemma choose : ∃ o, Rule F A a₀ obs.hn (obs.hc z.x) o := by
  by_cases h : Outer.delete cal A w.p (labels obs.hn (obs.hc z.x) z.ext)
  · obtain ⟨o,r⟩ := Insertion.exists_type cal h
    refine ⟨o,fun i m => ⟨(z.co.seed.ask i m).1,?_⟩⟩
    have q : onEdges a₀.J i = z.ext := Option.some.inj
      ((congrArg (Option.map (onEdges a₀.J)) m).symm.trans (z.cut_at h))
    rwa [edge_eq,q]
  exact ⟨false,fun j y => by rw [z.no_cut h] at y; contradiction⟩

lemma allowed (u : Clear F A a₀ hn hc) (r : Rule F A a₀ hn hc o) :
    Seeds.Allowed F.base A hn hc a₀.cut := by
  intro i m
  have y := (r i m).1
  exact ⟨y,by rw [edge_eq]; exact u _ (ring y),fun j v q => (u _ v q).elim⟩

lemma chosen (r : Rule F A a₀ hn hc o) :
    Insertion.Chosen F.base A w H a₀.q.order.π hn hc o := by
  intro e h
  rw [a₀.middle] at h
  obtain ⟨i,m,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (r i m).2

include pr in
lemma compatible (leν : η ≤ w.p.nu) (h : ready obs ε η k a₀ x₁)
    (u : Clear F A a₀ obs.hn (obs.hc x₁)) (r : Rule F A a₀ obs.hn (obs.hc x₁) o) :
    Compatible w F.base A β k obs.hn (obs.hc x₁) a₀ := by
  obtain ⟨m,⟨con,sz,stop⟩,_,res,dis,main⟩ := h
  have e := (obs.first x₁).setup.size
  refine ⟨res,⟨⟨graphOf a₀,η,leν,?_⟩,?_,allowed u r⟩,pr,dis,main⟩
  · rw [e]
    exact ⟨.refl,stop,le_rfl,con,sz,le_add_of_nonneg_right (mul_nonneg (by positivity) w.ha.le)⟩
  rw [e]
  simpa only [neg_mul,graphOf] using (Seeds.mem m).2.2

end
end CoulombR12.CycleDates
