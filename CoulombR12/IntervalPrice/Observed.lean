import CoulombR12.IntervalPrice.Origin

/-! Recover the root datum and the velocity, and recover the position on a block. -/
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

open TreeVolume (phaseDiff spanR)
include rk root₀ anchor₀ reads sample bound in
lemma root_inside : ‖Y₁.2‖ ≤ spanR F.base w.β := by
  have h := (bound sample e.left e.right e.property.1.ne _ anchor₀).root
  rw [reads.root]
  change ‖history P ((view a₀ r₀ t₁).L.anchor a₀.origin) a₀.origin.val‖ ≤ _
  rw [rooted rk,pin,max_eq_left anchor₀.1,show a₀.origin = a₀.ξ.val from
    a₀.fixed ((Spread.rank_map _ a₀.conn).trans rk),root₀]
  exact h

include rk root₀ ml left reads in
lemma measured (mark : paired a₀.q l₀) :
    Y₁.1 l₀ = phaseDiff P (a₀.turn.child l₀) (a₀.turn.father l₀) (pin r₀) := by
  rw [reads.kept l₀ (IntervalTree.forest ml rk),TreeVolume.datum,
    ite_eq_left ⟨mark,(Set.notMem_empty _)⟩]
  change TreeVolume.point (H:=H) P _ _ ((view a₀ r₀ t₁).L.anchor _) = _
  rw [child rk left root₀ ml mark]
  rfl

include rk root₀ ml left reads in
lemma velocity :
    (Y₁.1 l₀).2 =
      (phaseDiff P (a₀.turn.child l₀) (a₀.turn.father l₀) (pin (stamp l₀ r₀ t₁))).2 := by
  by_cases y : paired a₀.q l₀
  · rw [measured rk left root₀ ml reads y,stamp,ite_eq_left y]
  rw [reads.kept l₀ (IntervalTree.forest ml rk),TreeVolume.datum,
    ite_eq_right (fun h => y h.1),stamp,ite_eq_right y]
  rfl

def room (cal : Calibration B) (N : ℝ) (p : LocalTestParams) (W : ℝ) :=
  3*cal.C*radius N p W

def region (cal : Calibration B) (w : Coordinates.Range) (N : ℝ) (p : LocalTestParams)
    (W : ℝ) (j : Ed q₀) :=
  {u : RoughPin | ‖u.2.2‖ ≤ Volume.radius w cal W ∧
    (paired q₀ j → ‖u.2.1‖ ≤ room cal N p W)}

include rk root₀ ml left reads reg hit sample bound level pinned cost near in
lemma region_mem :
    (t₁ l₀,Y₁.1 l₀) ∈ region cal₀ w n p₀' W l₀ := by
  have eq := see (hn:=hn) (hc:=hc) left
  constructor
  · have h := TreeVolume.mark_of_ranges reg.setup.n₃
      (bound sample _ _ (a₀.turn.ne l₀) _ pinned)
    have g := Volume.scale_edge a₀.turn l₀ hn hc pinned (show cal₀.Applies (edge H hn hc l₀.val) by rw [eq];exact reg.cert e hit.iso)
    rw [eq] at g
    have u := g.trans (mul_le_mul_of_nonneg_left level.2.2 (zero_le_one.trans cal₀.cq))
    change ‖(Y₁.1 l₀).2‖ ≤ _
    rw [velocity rk left root₀ ml reads]
    exact h.uq.trans (mul_le_mul_of_nonneg_left u h.rpos.le)
  intro y
  rw [stamp,ite_eq_left y] at pinned
  change ‖(Y₁.1 l₀).1‖ ≤ _
  rw [measured rk left root₀ ml reads y,phaseDiff,Measured.read_distance (a₀.turn.ne l₀) hn hc]
  have z : labels hn hc s((a₀.turn.child l₀).val,(a₀.turn.father l₀).val) = e := by
    rw [←eq,a₀.turn.names]
    rfl
  rw [z]
  exact spatial reg hit cost level pinned (by
    have a := near y
    have c : 0 ≤ centre e := by obtain ⟨G,_⟩ := reg.cert e hit.iso; exact G.htau.1
    refine (mul_le_mul_of_nonneg_left ?_ level.1.le).trans a
    unfold pin
    rcases le_total r₀ 0 with l|l
    · rw [max_eq_right l,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
    rw [max_eq_left l])

end
end CoulombR12.IntervalPrice
