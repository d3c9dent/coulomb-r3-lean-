import CoulombR12.IntervalPrice.Radius

/-! Fix the root and its paired child at the selected physical time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalPrice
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
    {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {q₀ : Branch H}

variable {η v C : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open TreeVolume (Config pack Cell observedTimes)
open FirstEquality (picture code picture_meas code_meas)
open Restriction (localCost)
open MixedPins (equal)
variable {s : ℝ} {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)} {h₀ h₁ : Config (Ed q₀) → ℝ≥0∞}
open MixedPins (totalPrice weakPrice)
open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} 
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}
open FirstEquality (power power_plus power_le)
open Interior (marks overhead)
open Admission (Sources extract origin witnesses Eligible Reaches Active trial valid domain)

open VelocityVolume (area)
open VelocityTest (keptSet)
open Admission (eligible domain_known ready request shift emptyBound)
open CoulombR3.Section2.Background
open Returns Exceptional
attribute [local irreducible] Density.move
variable {τ C₁ : ℝ} {i₀ j₀ u₀ : Fin n} {y₀ z₂ : H.verts}
    {l₀ l₁ : Ed a₀.q}
open Seeds (invFactor treeLaw clocks raw)
open WindowTest (renew moved moved_bound)
variable {μ : Sym2 (Fin n) → Measure ℝ} {y₁ : State n} {u : Test a₀}
    {J₂' : Set ℝ} {m : MeasurableSet T₁}
open IntervalEvent (slice installment Hit Duo)
open Specification (Core)
variable (rk : graphNullity (graphOf a₀).coe = 0)
    {j₂ j₃ : Ed a₀.q} {s₁ s₂ : ℝ}
    {e f₀ : LocalEdge P} {p₀' : LocalTestParams}
open IntervalTail (span bill Costs)
open IntervalTree (seat trialAt either base)
open Passages.Angles (centre duration impact)
open VelocityTest (name)
variable {r₀ : ℝ} {p₁' : LocalTestParams} {W : ℝ}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal₀ A w.p Λ d M P)
    (hit : Hit F A p₀' s₁ s₂ e) (adj : e.Adj f₀)
    (cost : Costs cal₀ A p₀' P.N) (low : d ≤ p₀'.nu) (sp : p₀'.a = w.p.a)
    (ht : t ∈ Seeds.useTimes w F.base A d M Z k b hn hc H a₀.free)
    (left : label a₀.q l₀ = name e)
    (right : label a₀.q j₂ = name f₀) (plain : ¬Marks.marked F.base A.ψ f₀)

open Flight (adjusted)
open VelocityTest (keptSet name_ne)
open IntervalCapture (stamp see Total)
variable (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f₀ I₀ (graphOf a₀))
    (compat : Compatible w F.base A β k hn hc a₀)


variable (root₀ : a₀.ξ.val.val = e.left)
    (ml : l₀ ∈ internal a₀) (mr : j₂ ∈ internal a₀)
    (anchor₀ : r₀ ∈ Icc 0 P.t₁)
    {Y₁ : Phases (Ed a₀.q) × PhasePoint}
    (reads : Seeds.reads (seat a₀ r₀) P t₁ (boxScaleP0 n v) Y₁)
    (sample : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (bound : Volume.Bounded F w cal₀ A Λ d M ε D Z n)
    (level : Level W e)
    (pinned : pin (stamp l₀ r₀ t₁) ∈ Icc 0 P.t₁)
    (near : paired a₀.q l₀ → W*|r₀-centre e| ≤ radius n p₀' W)

def view (a₀ : Specification.Route w H) (r₀ : ℝ) (t : Times a₀.q) :=
  scene a₀.q a₀.i t (fun _ => r₀) a₀.F a₀.S

include rk in
lemma rooted :
    (view a₀ r₀ t₁).L.anchor a₀.origin = pin r₀ := by
  let c := view a₀ r₀ t₁
  have bs : Coordinates.Tree.Basis c.L a₀.q.order.forest a₀.q.order.R a₀.q.order.z
      (TreeVolume.putTimes a₀.q t₁) (setRoot a₀.q.order.blank a₀.q.order.R a₀.q.order.moves
        (TreeVolume.putTimes a₀.q t₁) (fun _ => r₀)) :=
    Coordinates.Tree.basis a₀.sound.ac a₀.sound.assign a₀.sound.sub a₀.sound.mt _ _
  have eq : a₀.origin = a₀.ξ.val := a₀.fixed ((Spread.rank_map _ a₀.conn).trans rk)
  have rp : c.L.parent a₀.ξ.val = none := bs.root_iff.mpr eq
  change c.L.anchor _ = _
  rw [eq,Layout.anchor,bs.root_time rp,setRoot,WindowTest.unlocked (a:=a₀) rk a₀.ξ.property]
  rfl

include rk root₀ ml left in
lemma child (mark : paired a₀.q l₀) :
    (view a₀ r₀ t₁).L.anchor (a₀.turn.child l₀) = pin r₀ := by
  let c := view a₀ r₀ t₁
  have bs : Coordinates.Tree.Basis c.L a₀.q.order.forest a₀.q.order.R a₀.q.order.z
      (TreeVolume.putTimes a₀.q t₁) (setRoot a₀.q.order.blank a₀.q.order.R a₀.q.order.moves
        (TreeVolume.putTimes a₀.q t₁) (fun _ => r₀)) :=
    Coordinates.Tree.basis a₀.sound.ac a₀.sound.assign a₀.sound.sub a₀.sound.mt _ _
  have rp : c.L.parent a₀.ξ.val = none :=
    bs.root_iff.mpr (a₀.fixed ((Spread.rank_map _ a₀.conn).trans rk))
  have eq := WindowTest.father (a:=a₀) (u₁:=⟨l₀,(Chords.inside_mem _).mp ml⟩) rk left root₀
  change l₀.val ∈ a₀.q.order.R.edgeSet at mark
  change a₀.turn.father l₀ = _ at eq
  rw [a₀.turn.names,eq] at mark
  have m : a₀.q.order.R.Adj (a₀.turn.child l₀) a₀.ξ.val := mark
  have pp : c.L.parent (a₀.turn.child l₀) = some a₀.ξ.val :=
    (bs.join (bs.sub m)).resolve_right (by rw [rp];simp)
  change c.L.anchor _ = _
  rw [Layout.anchor,bs.pair_time pp m,Layout.anchor,bs.root_time rp,setRoot,
    WindowTest.unlocked (a:=a₀) rk a₀.ξ.property]
  simp [pin]

end
end CoulombR12.IntervalPrice
