import CoulombR12.IntervalPermit.Accept

/-! Keep the occurrence, chosen route, dyadic band and certified deletion together. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalPermit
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

open IntervalPrice (upper Level Useful)
open IntervalVolume (Plain trials share grant reserve)
open Allocation (Issued)
variable (panel : Seeds.Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v 1 C 1 η k b m₁ r M₀ J₁ obs)
    (prepared : Ready F w cal₀ A Λ d M ε D Z v 2 k (b+1) n (J₁ ∩ Initial.inner F S₀ n))
    (len : a = A.Tbar)
    (delta : w.δ' ≤ w.p.deltaStar)
    (term : Graph.Terminal w D Z n)
    (reg₀ : ∀ x : X₀, Dates.Ready cal₀ A w.p Λ d M (obs.paths x))
    (flex : Volume.Flexible w cal₀ A Λ d M n)
    (tiny : θ ≤ p₀'.nu/100)
    (fund : reserve w cal₀ A (lim w.g k η) p₀' n)
    (use : Useful n p₀' W)
    (act : Active a₀ (lim w.g k η))
    (ml : l₀ ∈ internal a₀) (mr : j₂ ∈ internal a₀) (ne : l₀ ≠ j₂)
    (only₀ : Plain a₀ l₀)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))

open Flight (adjusted)
open MarkCost (Strong)
variable {χ τ : ℝ}
    (strong : w.ζ < χ)
    (fee : FullMark.Prices F w cal₀ A M 2 v τ n (J₁ ∩ Initial.inner F S₀ n))
    (log : 2 * (A.A * Real.log n) ≤ (n:ℝ)^p₀'.chi)
    (pair : Duo F w A β η k hn hc e f₀ I₀ (graphOf a₀))
    (co : Compatible w F.base A β k hn hc a₀) (cut : a₀.cut = none)

open IntervalMarks (Rich allowance)
variable {R₁ R₀ : Set (Test a₀)} {L₂ L₃ : ℝ≥0∞}

open IntervalPool (Case)
open VelocityTest (imageEdge keptSet upEdge downEdge)
variable (smallMark : 100*A.ψ < 3/10) (tiny₀ : w.ζ < 3/10)
    (floor₀ : ∀ j, a₀.q.order.π.middle = some j → Ordering.cost F.base A H hn hc j ≤ 1)
open TreeVolume (phaseDiff spanR)
open IntervalPrice (charge region observed)
open Volume (laws ceiling)
open IntervalVolume (simple unit volumeFee)
variable {Y₁ : Phases (Ed a₀.q) × PhasePoint}
    (reads : Seeds.reads (Seat.zero a₀) P t₁ (boxScaleP0 n v) Y₁)
    (real₀ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode false
      t₁ 0 a₀.F a₀.S P)
    (bound : Volume.Bounded F w cal₀ A Λ d M ε D Z n)
    (level : Level W e) (sh : Volume.OnShell L₁ a₀.F hn hc)
    (off : ¬paired a₀.q l₀)
    (nn : 3 ≤ (n:ℝ)) (abo : Volume.OrdinaryFees w B A n) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (qp : 0 < W)
open Specification (cycle_edge)
variable (pr : Proper a₀.q.order) (small₁ : (graphOf a₀).edgeSet.ncard ≤ lim w.g k η)
    (leν : η ≤ w.p.nu)

structure Entry (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (ε η : ℝ) (k : ℕ) (a₀ : Specification.Route w H) (p : LocalTestParams) (W : ℝ) where
  x : X₀
  s : ℝ
  t : ℝ
  e : LocalEdge (obs.paths x)
  f : LocalEdge (obs.paths x)
  I : Full n
  ready : Admission.ready obs ε η k a₀ x
  root : a₀.ξ.val.val = e.left
  hit : Hit F A p s t e
  duo : Duo F w A β η k obs.hn (obs.hc x) e f I (graphOf a₀)
  level : Level W e
  plain : ¬Marks.marked F.base A.ψ f
  small : (graphOf a₀).edgeSet.ncard ≤ lim w.g k η
  allowed : mask obs a₀ x
  co : Compatible w F.base A β k obs.hn (obs.hc x) a₀

variable (c : Entry obs ε η k a₀ p₀' W)

def Entry.paid (c : Entry obs ε η k a₀ p₀' W) (d M v : ℝ) (b : ℕ) (S : Set (Test a₀)) :=
  ∃ u ∈ S, u.Captures obs d M v k b c.x (ENNReal.ofReal (installment A p₀' c.s c.t c.f))

def Entry.removed (c : Entry obs ε η k a₀ p₀' W) (χ : ℝ) :=
  Spread.removed a₀ = some (name c.f) ∧ Marks.weight c.f σ A.Tbar A.A ≤ (n:ℝ)^(-χ)

def Entry.fast (c : Entry obs ε η k a₀ p₀' W) (χ : ℝ) :=
  c.removed χ ∨ a₀.cut = none ∧ IntervalDecision.Heavy F A a₀ χ obs.hn (obs.hc c.x) c.e

def Entry.toCase (c : Entry obs ε η k a₀ p₀' W) (h : a₀.cut = none) :
    Case obs ε η k a₀ p₀' W :=
  ⟨c.x,c.s,c.t,c.e,c.f,c.I,c.ready,c.root,c.hit,c.duo,c.level,c.plain,
    ⟨c.co.proper,h,c.small⟩,c.co⟩

include ep caps log strong in
lemma Entry.saved (m : label a₀.q l₀ = name c.e) (fast : c.fast χ) :
    MarkCost.rest F.base A a₀ l₀ obs.hn (obs.hc c.x) *
      ENNReal.ofReal (installment A p₀' c.s c.t c.f) ≤ power n (allowance w p₀'-χ) := by
  rcases fast with ⟨u,v⟩|⟨z,j⟩
  · exact IntervalDecision.removed (obs.first c.x) c.hit ep caps log c.duo c.co v u l₀ le_rfl
  exact IntervalDecision.save (obs.first c.x) c.hit m c.plain ep caps log c.duo c.co
    (.inr ⟨z,strong,j⟩)

include c caps smallMark tiny₀ in
lemma Entry.main :
    ∃ j ∈ internal a₀, label a₀.q j = name c.e :=
  IntervalDecision.core_of (IntervalDecision.present (obs.first c.x) c.hit caps c.duo c.co
    smallMark tiny₀ (at_most c.allowed))

include co in
lemma unmarked (m : marks a₀ = ∅) (j : Ed a₀.q) (h : j ∈ internal a₀) :
    ¬tagged a₀.F a₀.q j ∧ ¬paired a₀.q j := by
  have u : ¬tagged a₀.F a₀.q j := by
    intro z
    have g : j ∈ marks a₀ := Finset.mem_filter.mpr ⟨h,z⟩
    simp [m] at g
  exact ⟨u,mt (IntervalPrice.pair_tag co j) u⟩

include c in
lemma Entry.useful (large : 8 ≤ (n:ℝ)^p₀'.nu) : Useful n p₀' W := by
  have s := obs.first c.x
  have a := c.hit.fast
  rw [s.setup.size] at a
  exact IntervalPrice.many _ _ (by rw [←s.setup.size];exact (by linarith [s.setup.n₃])) large
    (a.trans c.level.2.2)

end
end CoulombR12.IntervalPermit
