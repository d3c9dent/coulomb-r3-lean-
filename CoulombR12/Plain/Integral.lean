import CoulombR12.Plain.Tests
import CoulombR12.MixedPins.Support

/-! The joint integral of the actual plain event, with all rank and stamp tests discharged. -/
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

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}


variable (h : Hit F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃ hn hc t)
    (prep : Restriction.Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (loc : Placed B₁ a₀.q a₀.x) (bound : Ordering.Bounds w cal₀ A k K d n)
    (l : Room w A) (dp : d+Monitor.α₀/2 ≤ 1/10)

structure Options (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M ε D Z c₀ d₁ D₁ v C₀ C L₀ : ℝ) (k b m₁ r n : ℕ)
    (J₁ : Set PhasePoint) : Prop where
  prep : Restriction.Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁
  n₃ : 3 ≤ (n:ℝ)
  l₀ : 1 ≤ L₀
  room : Room w A
  dp : d+Monitor.α₀/2 ≤ 1/10
  large : Volume.extent w F.base ≤ ForceTree.window F C
  basic : Short.Estimates.{0} F S₀ cal₀ w A c₀ d₁ D₁ m₁ C (Primitive.cap F C)
    (ForceTree.window F C) (Volume.constant w F.base A) (Volume.ceiling w F.base A) 3 (ForceTree.region F C) n
  budget : Short.Estimates.{0} F S₀ cal₀ w A c₀ d₁ D₁ m₁ C (Primitive.cap F C)
    (ForceTree.window F C) (Anchors.density F w A C) (Anchors.bound F w A C) 3 (ForceTree.region F C) n
  small : w.β ≤ Fan.β₀/4000
  ready : Anchors.Costs F cal₀ A n
  big : Ranks.Enough r
  bounds : Ordering.Bounds w cal₀ A k (Outer.constant cal₀ A M) d n

include h prep in
lemma Hit.graphs : J₂ ≤ a₀.q.tree ∧ J₃ ≤ a₀.q.tree := by
  have a (l : Primitive.Level) : graph l σ A P H ≤ a₀.q.tree :=
    fun _ _ e => a₀.sub (MixedPins.forest_at prep.ready prep.delta prep.term prep.ok h.real e)
  rw [h.full,h.reduced]
  exact ⟨a _,a _⟩

def Joint (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z c₀ d₁ D₁ : ℝ) (k b m₁ M₀ : ℕ) (J₁ : Set PhasePoint)
    (a₀ : Ticket w g H) (S : Finset (Ed a₀.q)) (J₂ J₃ : SimpleGraph H.verts)
    (L₁ : Volume.Shell a₀.q) (τ : State n → ℝ) (Ω : State n → Ed a₀.q → Measure ℝ)
    (R : Set (State n × Times a₀.q)) :=
  ∀ y v, (y,v) ∈ R → ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (t : Pins.Times n), history P 0 = y ∧ τ y = P.t₁ ∧ project a₀.q t = v ∧
    Hit F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃ hn hc t ∧
    Volume.Actual F.base A w a₀.i M a₀.q Ω hn hc ∧ Volume.OnShell L₁ a₀.F hn hc ∧
    (∀ j, history P 0 j ∈ J₁)

variable (opt : Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (joint : Joint F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ J₁ a₀ S J₂ J₃ L₁ τ Ω R)

include joint in
theorem source : Restriction.Source F w cal₀ A Λ β d M ε D Z k b a₀.i J₁ a₀.q .plain false
    0 a₀.F a₀.S a₀.turn ∅ L₁ τ Ω R (event F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃) := by
  intro y v m
  obtain ⟨P,hn,hc,t,u,z,rfl,hit,a₁,sh,init⟩ := joint _ _ m
  refine ⟨P,hn,hc,u,z,hit.real,?_,a₁,sh,hit.paid,init,hn,hc,t,rfl,hit⟩
  exact fun e h => (Set.notMem_empty e h).elim

include opt joint in
theorem integral (mt : Measurable τ) (mr : MeasurableSet R) :
    Volume.payment F.base Ω R 1 ≤ Ranks.invoice F w A Z v C
      (Pins.variationCap Z (Pins.shifts w.g k b)) k b r M₀ g a₀.q := by
  rcases R.eq_empty_or_nonempty with e|⟨⟨y,u⟩,m⟩
  · simp [Volume.payment,e]
  obtain ⟨P,hn,hc,t,_,_,_,hit,_⟩ := joint _ _ m
  obtain ⟨B₁,loc,field⟩ := MixedPins.stage F a₀.tree a₀.x
  exact Ranks.estimate (source joint) opt.prep hit.plan bins hit.cover opt.n₃ opt.l₀
    (block_tagged hit.compat) loc a₀.tree opt.large field opt.basic opt.budget opt.small
    (tests opt.prep loc opt.bounds opt.room opt.dp) fans (visible loc opt.room) opt.ready
    mt mr measurable_const (fun _ => le_rfl) opt.big (nontrivial a₀) hit.compat.split
    a₀.small a₀.bridges

end
end CoulombR12.Plain
