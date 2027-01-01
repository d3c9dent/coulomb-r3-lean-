import CoulombR12.IntervalTree.Bins

/-! Read both phases of a block exactly at a fixed time in the stopped interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalTree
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

variable {r₀ : ℝ}
    (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (sample : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (gap : Extraction.Gap F.base A w (labels hn hc) H a₀.i)
    (ht : t ∈ Dates.admitted F.base A w (labels hn hc) H k b d M Z a₀.free hn)
    (rooted : r₀ ∈ Icc 0 P.t₁)

def seat (a₀ : Specification.Route w H) (r₀ : ℝ) : Seat a₀ :=
  ⟨fun _ _ => r₀,∅,measurable_const,fun _ _ _ => rfl,fun _ m => (Set.notMem_empty _ m).elim⟩

def trialAt (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (a₀ : Specification.Route w H) (r₀ : ℝ) (m : MeasurableSet T₁)
    {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
    (meas : ∀ L, Measurable (U L)) : Test a₀ :=
  { Admission.trial obs a₀ false m (U:=U) meas with
    seat := seat a₀ r₀
    fixed := by intros; rfl }

include c cut sample gap ht rooted in
lemma real :
    Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode false
      (project a₀.q t) (fun _ => r₀) a₀.F a₀.S P := by
  refine ⟨hn,hc,t,sample,c.res,c.seed,rfl,c.res.gen,c.dist,c.main,
    Response.readings rfl rfl (request a₀ gap) ?_ ht,fun _ _ => rooted,?_⟩
  · intro e _ m; simp [Specification.Route.free] at m
  intro e m
  rw [c.res.choice] at m
  simp [Specification.Route.mode,Coordinates.Range.Given,cut] at m

include c cut sample gap ht rooted in
theorem original (eq : u.seat = seat a₀ r₀) (side : u.side = false) :
    Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc (project a₀.q t) := by
  have z := real c cut sample gap ht rooted
  refine ⟨c,sample,(by rw [eq,side];exact z),(by rw [eq];exact fun _ h => (Set.notMem_empty _ h).elim),
    Measured.restrict_band z rfl ht (fun _ _ _ => rfl),?_,fun p => Stamped.exact_time a₀.span p _ ht,?_⟩
  · intro j
    have v := mem_label a₀.span j
    by_cases r : Extraction.block F.base A w a₀.free.slot (labels hn hc (label a₀.q j))
    · change -A.Tbar ≤ t (label a₀.q j)
      rw [Dates.anchor ht v r]
      exact neg_nonpos.mpr A.tp.le
    exact le_trans (neg_le_neg (min_le_left ..)) (Dates.reading sample.data ht v r).time.1
  intro j _ clear
  have h := mem_label a₀.span j
  exact ⟨a₀.free,Dates.reading sample.data ht h (fun g => clear ((c.dist _ h).mp g.1))⟩

end
end CoulombR12.IntervalTree
