import CoulombR12.IntervalQuick.Pay

/-! Integration on the cyclic tree cancels the inverse square of the main speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalQuick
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

include nn abo vp vl off use in
lemma pin_cost (cal : Calibration B) (δ : ℝ) (L : Volume.Shell a₀.q)
    (g : Ed a₀.q → RoughPin) {z : PhasePoint} (root₁ : ‖z‖ ≤ spanR B w.β) :
    lmarginal (laws w cal A v L a₀.F) {l₀}
      (fun y => upper w cal A p₀' W δ a₀.F l₀ L (y,z)) g ≤
    ENNReal.ofReal 6 * power n (-1+6*p₀'.chi) * volumeFee w cal A n * power n δ := by
  have y := IntervalVolume.grid nn use l₀
  rw [IntervalVolume.trials,ite_eq_right off,Nat.cast_one,one_mul] at y
  rw [lmarginal_singleton]
  simp only [upper,root₁,ite_true,update_self]
  rw [←show (region cal w n p₀' W l₀).indicator
    (fun _ => charge cal A p₀' W a₀.F L l₀ * power n δ) =
    fun x => if x ∈ region cal w n p₀' W l₀ then charge cal A p₀' W a₀.F L l₀ * power n δ
      else 0 from rfl,lintegral_indicator_const (IntervalPrice.region_meas ..),mul_right_comm]
  refine mul_le_mul_left ?_ _
  refine (IntervalVolume.compensated nn abo vp vl use.1 cal L a₀.F p₀' l₀).trans ?_
  rw [mul_left_comm,mul_comm]
  exact mul_le_mul_left y _

include abo vp vl only₀ sz in
lemma residual (L : Volume.Shell a₀.q) (cal : Calibration B) :
    (∏ i ∈ internal a₀ \ {l₀}, laws w cal A v L a₀.F i univ) ≤
      ENNReal.ofReal (ceiling w B A)^J₀ := by
  have w₁ : (internal a₀ \ {l₀}).card ≤ J₀ := (Finset.card_le_card Finset.sdiff_subset).trans sz
  refine le_trans ?_ (pow_le_pow_right₀ (Stamped.cap_pos w B A) w₁)
  rw [←Finset.prod_const]
  refine Finset.prod_le_prod fun i h => ?_
  obtain ⟨u,l⟩ := Finset.mem_sdiff.mp h
  have q := only₀ i u (fun e => l (Finset.mem_singleton.mpr e))
  rw [Volume.price_eq _ _ _ _ _ _ _ q.2,ite_eq_right q.1,one_smul]
  exact (abo.control _ vp vl i).mass

def overhead (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (n : ℕ) :=
  ENNReal.ofReal 6 * volumeFee w cal A n * Interior.size (spanR B w.β)

include nn abo vp vl off use ml only₀ sz in
theorem total (cal : Calibration B) (δ : ℝ) (L : Volume.Shell a₀.q) :
    localCost (laws w cal A v L a₀.F) (internal a₀)
      (upper w cal A p₀' W δ a₀.F l₀ L) ≤
    ENNReal.ofReal (ceiling w B A)^J₀ *
      (overhead w cal A n * power n (-1+6*p₀'.chi) * power n δ) := by
  let S := closedBall (0:PhasePoint) (spanR B w.β)
  let t := ENNReal.ofReal 6 * power n (-1+6*p₀'.chi) * volumeFee w cal A n * power n δ *
    ENNReal.ofReal (ceiling w B A)^J₀
  unfold localCost
  refine (lintegral_mono (g:=S.indicator (fun _ => t)) ?_).trans_eq ?_
  · intro z
    by_cases z₀ : ‖z‖ ≤ spanR B w.β
    · rw [indicator_of_mem (show z ∈ S from mem_closedBall_zero_iff.mpr z₀)]
      have mf := (measurable_upper w cal A p₀' W δ a₀.F l₀ L).comp
        (measurable_id.prodMk (measurable_const (a:=z)))
      exact (Restriction.const_margin (Finset.singleton_subset_iff.mpr ml) mf
        (fun y _ => pin_cost use off nn abo vp vl cal δ L y z₀)).trans
          (mul_le_mul_right (residual only₀ abo vp vl sz L cal) _)
    simp [upper,z₀,lmarginal]
  rw [lintegral_indicator_const (show MeasurableSet S from measurableSet_closedBall)]
  change t * Interior.size (spanR B w.β) = _
  unfold overhead t
  ring

end
end CoulombR12.IntervalQuick
