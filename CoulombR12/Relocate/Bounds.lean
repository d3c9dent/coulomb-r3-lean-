import CoulombR12.Relocate.Move

/-! The positive physical charge costs at most a logarithm times the physical time measure in the allowed domain. -/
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

def insideWindow (A : Graph.Settings) (e : LocalEdge P) (s₁ s₂ : ℝ) :=
  slice s₁ s₂ ∩ Dates.domain A e
lemma inside_m : MeasurableSet (insideWindow A e s₁ s₂) :=
  (measurableSet_Icc.inter measurableSet_Ioi).inter measurableSet_Icc

include sch in
lemma D_bound (e : LocalEdge P) (E : Set ℝ) :
    (e.dStar A.Tbar).real E ≤ A.A*Real.log (n:ℝ)*(Dates.physical B A e).real E := by
  let := (sch.setup.omega B A e).finite
  have m : (e.omega B.T A.Tbar A.A).withDensity (fun t => ENNReal.ofReal (e.hatQ t)) ≤
      e.omega B.T A.Tbar A.A := by
    apply le_trans (b:=(e.omega B.T A.Tbar A.A).withDensity (fun _ => 1))
    · apply withDensity_mono
      filter_upwards with t
      exact ENNReal.ofReal_le_one.mpr (min_le_left ..)
    rw [withDensity_const,one_smul]
  have b := e.dStar_dom sch.setup.h0 B.hT A.tp A.ap sch.setup.n₃ E
  rw [smul_apply,smul_eq_mul,sch.size] at b
  have y := b.trans (mul_le_mul_right (m E) _)
  have z := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) y
  have nn : 1 ≤ (n:ℝ) := by rw [←sch.size];linarith [sch.setup.n₃]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg A.ap.le (Real.log_nonneg nn))] at z
  exact z

include sch in
lemma D_inside (e : LocalEdge P) (s₁ s₂ : ℝ) :
    (e.dStar A.Tbar).real (slice s₁ s₂) ≤
      A.A * Real.log n * (Dates.physical B A e).real (insideWindow A e s₁ s₂) := by
  have fin := (sch.setup.omega B A e).finite
  have sub : slice s₁ s₂ ⊆ insideWindow A e s₁ s₂ ∪ (Dates.domain A e)ᶜ :=
    fun x m => (em (x ∈ Dates.domain A e)).imp (fun h => ⟨m,h⟩) id
  have b := (measureReal_mono (μ:=Dates.physical B A e) sub).trans (measureReal_union_le _ _)
  rw [Dates.domain_full sch.setup B A e,add_zero] at b
  have nn : 1 ≤ (n:ℝ) := by rw [←sch.size];linarith [sch.setup.n₃]
  exact (D_bound sch e _).trans (mul_le_mul_of_nonneg_left b
    (mul_nonneg A.ap.le (Real.log_nonneg nn)))

end
end CoulombR12.Relocate
