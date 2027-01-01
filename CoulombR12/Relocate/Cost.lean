import CoulombR12.Relocate.Bounds

/-! After disintegration the amplification of the graph clock cancels on the charged unmarked edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Relocate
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

open IntervalEvent (slice installment)
variable {s₁ s₂ : ℝ} {e : LocalEdge P} {p₀ : LocalTestParams}
  (sch : Dates.Schedule cal A w.p d M P) (off : ¬Marks.marked B A.ψ e)

def rate (A : Graph.Settings) (p : LocalTestParams) (n : ℕ) :=
  2*(n:ℝ)^(10*p.chi)*(A.A*Real.log n)

def unit (B : VlasovBackground) (A : Graph.Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  ENNReal.ofReal (rate A p n / Graph.ratio B A e P.t₁)

include sch in
lemma rate_nn (p : LocalTestParams) : 0 ≤ rate A p n := by
  have h : 1 ≤ (n:ℝ) := by rw [←sch.size];linarith [sch.setup.n₃]
  exact mul_nonneg (by positivity) (mul_nonneg A.ap.le (Real.log_nonneg h))

include sch off
lemma move_in (p : LocalTestParams) (i : ℕ) :
    ENNReal.ofReal (installment A p s₁ s₂ e) ≤
      Dates.fresh B A w i M e (insideWindow A e s₁ s₂) * unit B A p e := by
  let S := insideWindow A e s₁ s₂
  let r := Graph.ratio B A e P.t₁
  have rp : 0 < r := zero_lt_one.trans_le (sch.setup.ratio_lb B A e ⟨sch.date.le,le_rfl⟩)
  have fin := sch.setup.finite B A e P.t₁
  rw [Dates.fresh,ite_eq_right off,unit]
  conv_rhs => lhs;rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (Graph.law B A e P.t₁).real S * (rate A p n / r)
  rw [sch.restricted off]
  unfold installment
  refine (mul_le_mul_of_nonneg_left (D_inside sch e s₁ s₂) (by positivity)).trans_eq ?_
  change _ = r * _ * _
  unfold rate
  field_simp
  ring

lemma move_out (p : LocalTestParams) (i : ℕ) :
    unit B A p e * Dates.fresh B A w i M e univ =
      ENNReal.ofReal (rate A p n * Marks.weight e B.T A.Tbar A.A) := by
  have rp := zero_lt_one.trans_le (sch.setup.ratio_lb B A e ⟨sch.date.le,le_rfl⟩)
  rw [unit,Chords.clock_total sch,←ENNReal.ofReal_mul (div_nonneg (rate_nn sch p) rp.le)]
  congr 1
  have g := sch.setup.total_pos B A e ⟨sch.date.le,le_rfl⟩
  rw [Graph.total,ite_eq_right off] at g ⊢
  rw [Graph.ratio,div_div_eq_mul_div,div_mul_cancel₀ _ g.ne',
    sch.setup.real_end]

end
end CoulombR12.Relocate
