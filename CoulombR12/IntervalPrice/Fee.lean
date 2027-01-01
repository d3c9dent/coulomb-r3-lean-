import CoulombR12.IntervalPrice.Extra

/-! Bind a shell by the physical speed and cancel the marked density multiplier. -/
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


def toll (cal : Calibration B) (A : Graph.Settings) (L : Volume.Shell q₀)
    (D : Set (Sym2 (Fin n))) (j : Ed q₀) :=
  if paired q₀ j then (n:ℝ)*Volume.flat B A n (L.speed j)
  else if tagged D q₀ j then Volume.separateFactor cal A n (L.height j) else 1

def price (N : ℝ) (p : LocalTestParams) (j : Ed q₀) (Q : ℝ) :=
  if paired q₀ j then 2*N else 4*N^(-1+6*p.chi)/Q^2

def Level (Q : ℝ) (e : LocalEdge P) := 0 < Q ∧ Q ≤ e.initialScale ∧ e.initialScale ≤ 2*Q

lemma toll_pos (cal : Calibration B) (A : Graph.Settings) (L : Volume.Shell q₀)
    (D : Set (Sym2 (Fin n))) (j : Ed q₀) (nn : 3 ≤ (n:ℝ)) : 0 < toll cal A L D j := by
  unfold toll
  split
  · have a : 0 < (n:ℝ) := by linarith
    unfold Volume.flat
    positivity [L.pos j]
  split
  · exact Volume.separate_pos _ _ nn (L.hp j)
  exact one_pos

include reg cost in
lemma calibration : A.A * Real.log P.N / cal₀.lower ≤ P.N^p₀'.chi := by
  have g := mul_pos A.ap (log_pos_of_three_le reg.setup.n₃)
  have f := cost.lower
  rw [Real.rpow_neg P.hN.le,le_inv_mul_iff₀ g,←div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos P.hN _),mul_comm cal₀.lower] at f
  exact (div_le_iff₀ cal₀.lp).mpr f

lemma paid_separate {N x q Q h : ℝ} (np : 0 < N) (qp : 0 < q) (pp : 0 < Q) (low : Q ≤ q)
    (hp : 0 < h) (h₁ : N^(1-5*x)*q^3 ≤ 2*h)
    (g : A.A * Real.log N / cal.lower ≤ N^x) :
    (N^(Graph.inflation B A.ψ)/q)⁻¹ * Volume.separateFactor cal A N h ≤
      4*N^(-1+6*x)/Q^2 := by
  have c := cal.lp
  have h₂ : N^(1-5*x)*Q^2*q ≤ 2*h :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp.le low 2)
        (Real.rpow_nonneg np.le _)) qp.le) (by rw [mul_assoc,←pow_succ]; exact h₁)
  rw [show -1+6*x = x-(1-5*x) by ring,Real.rpow_sub np]
  unfold Volume.separateFactor
  calc
    _ = 2*(A.A*Real.log N/cal.lower)*q/h := by field_simp
    _ ≤ 2*N^x*q/h := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [h₂]

lemma paid_plain {N x q Q m : ℝ} (np : 1 ≤ N) (xp : 0 < x) (pp : 0 < Q) (low : Q ≤ q)
    (h₁ : N^(1-4*x)*q^2 ≤ m) : m⁻¹ ≤ 4*N^(-1+6*x)/Q^2 := by
  have np₀ := zero_lt_one.trans_le np
  have a := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp.le low 2)
    (Real.rpow_nonneg np₀.le _)).trans h₁
  rw [←one_div m]
  refine (one_div_le_one_div_of_le (by positivity) a).trans ?_
  rw [div_mul_eq_div_div,one_div,←Real.rpow_neg np₀.le]
  exact div_le_div_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le np (by linarith : -(1-4*x) ≤ -1+6*x)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (sq_nonneg _)

end
end CoulombR12.IntervalPrice
