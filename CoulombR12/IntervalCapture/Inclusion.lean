import CoulombR12.IntervalCapture.Stamp

/-! Lift the positive old completion and retain the sample in the joint event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalCapture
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


variable {E₀ E₁ : LocalEdge (obs.paths x₁)}
    (ready₀ : ready obs ε η k a₀ x₁)
    (rooted : r₀ ∈ Icc 0 (obs.paths x₁).t₁)
    (lft : label a₀.q l₀ = name E₀)
    (rgt : label a₀.q j₂ = name E₁)
    (original : ∀ z ∈ either obs d M ε η k b a₀ r₀ j₂, (z.1.val,z.2) ∈ u.event)
    (valid₀ : u.Valid obs cal₀ d M ε k (b+1))
    (oldDate : t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc x₁) H a₀.free)

lemma measurable (len : a = A.Tbar) :
    MeasurableSet (Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc x₁) H a₀.free) := by
  exact ((Draws.book obs len).along (fun _ : Pins.Times n => x₁) measurable_const).admitted
    obs.hn (fun _ => obs.hc x₁) w H measurable_id k b d M Z a₀.free (by simp [Specification.Route.free])

include valid₀ in
lemma live (x₁ : X₀) (ev : (x₁.val,t) ∈ u.event) :
    Realizes F w cal₀ A Λ β d M ε D Z k (b+1) a₀.i a₀.q a₀.mode u.side
      (project a₀.q t) (u.seat.u (project a₀.q t)) a₀.F a₀.S (obs.paths x₁) := by
  obtain ⟨x,h,r⟩ := valid₀ _ _ ev
  obtain rfl := Subtype.ext h
  exact r.real

include ready₀ rooted original oldDate in
lemma fixed : (x₁.val,t) ∈ u.event := original (x₁,t) (.inl ⟨rooted,ready₀,oldDate⟩)

include ready₀ rooted original rgt in
lemma inserted (weak : Moments.Minor w A E₁)
    (new : t (label a₀.q j₂) ∈ Relocate.insideWindow A E₁ s₁ s₂)
    (past : Relocate.Past (clocks w F.base A M a₀ obs.hn (obs.hc x₁)) (label a₀.q j₂) t
      (Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc x₁) H a₀.free)) :
    (x₁.val,t) ∈ u.event := by
  apply original (x₁,t)
  refine Or.inr ⟨?_,?_⟩
  · show Relocate.Past _ _ _ _
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr past)
      (measure_mono fun s h => show (x₁,update t (label a₀.q j₂) s) ∈ base obs d M ε η k b a₀ r₀ from
        ⟨rooted,ready₀,h⟩))
  change Moments.Minor w A (edge H obs.hn (obs.hc x₁) j₂.val) ∧
    t (label a₀.q j₂) ∈ Dates.domain A (edge H obs.hn (obs.hc x₁) j₂.val)
  rw [see (hn:=obs.hn) (hc:=obs.hc x₁) rgt]
  exact ⟨weak,new.2⟩

end
end CoulombR12.IntervalCapture
