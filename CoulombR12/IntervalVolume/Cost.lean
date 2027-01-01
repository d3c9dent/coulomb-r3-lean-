import CoulombR12.IntervalVolume.Grid

/-! After summing all root times the price is within the tree target. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalVolume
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

open IntervalPrice (price charge toll upper feeAt region radius density room Useful)
open Volume (laws ordinaryLaw extent extent_pos ceiling)
open TreeVolume (spanR)
open Spread (Mild)
variable {N₀ : ℕ} {G : Measure RoughPin}
    (nn : 3 ≤ (n:ℝ))
    (abo : Volume.OrdinaryFees w B A n) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (ok : Useful n p₀' W) (qp : 0 < W)


def grant (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (J : ℕ)
    (p : LocalTestParams) (W : ℝ) (j : Ed q₀) :=
  overhead w cal A J n * power n (-p.nu+10*p.chi) *
    (ENNReal.ofReal (price n p j W) * ENNReal.ofReal (unit n p W j))

def reserve (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (J : ℕ)
    (p : LocalTestParams) (n : ℕ) :=
  overhead w cal A J n * ENNReal.ofReal 6 ≤ power n (p.nu/4)

theorem eventually_reserve (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (J : ℕ) (p : LocalTestParams) :
    ∀ᶠ n in atTop, reserve w cal A J p n :=
  ((mild w cal A J).mul (Mild.real 6)) _ (by linarith [p.hnu_pos])

include nn ok rk in
theorem aggregate (fund : reserve w cal A J₀ p₀' n) (tiny : θ ≤ p₀'.nu/100) (v : ℝ) :
    (∑ _ : Fin (trials p₀' W l₀), grant w cal A J₀ p₀' W l₀) ≤
      Seeds.target θ v a₀ := by
  have z := a₀.rank_one (by rw [Spread.rank_map _ a₀.conn]; exact rk.le.trans (by decide))
  have np : 0 < (n:ℝ) := by linarith
  rw [Seeds.target,z,Nat.cast_zero,mul_zero,sub_zero,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,grant,mul_left_comm (trials _ _ _:ℝ≥0∞)]
  apply le_trans (mul_le_mul_right (grid nn ok l₀) _)
  rw [mul_mul_mul_comm]
  apply le_trans (mul_le_mul_left fund _)
  rw [←power_plus np,←power_plus np]
  exact power_le (by linarith) (by unfold LocalTestParams.chi;linarith [p₀'.hnu_pos])

def share (p : LocalTestParams) (W : ℝ) (j : Ed q₀) := (trials p W j : ℝ≥0∞)⁻¹

lemma seats (p : LocalTestParams) (W : ℝ) (j : Ed q₀) :
    (trials p W j : ℝ≥0∞) ≠ 0 := by
  simp only [Ne, Nat.cast_eq_zero,trials]
  split <;> simp

lemma full (p : LocalTestParams) (W : ℝ) (j : Ed q₀) :
    (∑ _ : Fin (trials p W j), share p W j) ≤ 1 := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,share,
    ENNReal.mul_inv_cancel (seats _ _ _) (by finiteness)]

include nn ok rk in
lemma allot (fund : reserve w cal A J₀ p₀' n) (tiny : θ ≤ p₀'.nu/100) (v : ℝ) :
    grant w cal A J₀ p₀' W l₀ ≤ share p₀' W l₀ * Seeds.target θ v a₀ := by
  have y := aggregate (l₀:=l₀) rk nn ok fund tiny v
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at y
  refine le_trans ?_ (mul_le_mul_right y (share p₀' W l₀))
  rw [share,←mul_assoc,ENNReal.inv_mul_cancel (seats _ _ _) (by finiteness),one_mul]


end
end CoulombR12.IntervalVolume
