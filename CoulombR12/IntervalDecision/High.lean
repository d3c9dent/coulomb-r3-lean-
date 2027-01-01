import CoulombR12.IntervalPool.Tree
import CoulombR3.Section3.WindowThreshold

/-! A prescribed deletion below unit graph weight preserves every high threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalDecision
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

include tr co floor₀ in
lemma high :
    FirstEquality.High a₀.J.coe (FirstEquality.part a₀.J a₀.q.tree)
      ((Graph.sums F.base A (labels hn hc) P.t₁ ∘ embedEdge H) ∘ embedEdge a₀.J)
      ((n:ℝ)^w.ζ) := by
  have np : 1 ≤ P.N := by linarith [tr.setup.n₃]
  have full : FirstEquality.High H.coe a₀.q.tree
      (Graph.sums F.base A (labels hn hc) P.t₁ ∘ embedEdge H) (P.N^w.ζ) := by
    intro x l u v h b no
    have s := co.res
    have out : s(u,v) ∈ a₀.q.order.π.omitted := by
      by_contra z
      exact no (s.sub.1 (deleteEdges_adj.mpr ⟨h,z⟩))
    have mem : s(u,v) ∈ covered a₀.q.order.moves := by
      rw [Coordinates.Range.Order.moves,covered_append]
      rcases Finset.mem_union.mp out with a|a
      · exact Finset.mem_union_left _ a
      rcases Finset.mem_union.mp a with a|a
      · have b' := floor₀ s(u,v) (by simpa using a)
        exact ((lt_trans l b).not_ge (b'.trans (Real.one_le_rpow np (by linarith [w.hz,w.p.hlam_pos])))).elim
      exact Finset.mem_union_right _ a
    have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
    obtain ⟨j,E,t,p,_⟩ := FirstEquality.group_of_high book mem (l.trans b)
      (fun j h => Chords.available a₀.slot np (h.trans_le s.gen.sound.drop.len))
    apply Coordinates.around t.loop t.mem
    intro i j m ne
    have d : a₀.q.tree.Adj i j := edgeSet_mono s.sub.1 (p _ m ne)
    exact (show (above a₀.q.tree (Graph.sums F.base A (labels hn hc) P.t₁ ∘ embedEdge H) x).Adj i j from
      ⟨d,b.trans_le (t.least _ m ne)⟩).reachable
  rw [tr.setup.size] at full
  exact full.part a₀.tree a₀.held.connect

include tr caps hit smallMark in
lemma adjacent {j : Sym2 (Fin n)} (near : e.Adj (labels hn hc j))
    (h : (n:ℝ)^((3:ℝ)/10) ≤ Graph.sums F.base A (labels hn hc) P.t₁ j) : False := by
  have z : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have off : ¬Marks.marked F.base A.ψ (labels hn hc j) := by
    intro m
    have a := (tr.past.tests.marked_bound m).2 e (IntervalEvent.flip near)
    rw [tr.setup.size] at a
    exact (Real.rpow_lt_rpow_of_exponent_lt z smallMark).not_ge (hit.big.trans a)
  have gain := Flight.no_gain tr caps j ((Real.rpow_le_rpow_of_exponent_le z.le
    (show -(4*w.α) ≤ 3/10 by linarith [w.ha])).trans h)
  rw [←gain,adjusted,ite_eq_right off] at h
  have t := p₀'.hlamStar_lt
  norm_num at t
  exact (Real.rpow_lt_rpow_of_exponent_lt z
    (by linarith : p₀'.lamStar < 3/10)).not_ge (h.trans (hit.low _ near))

end
end CoulombR12.IntervalDecision
