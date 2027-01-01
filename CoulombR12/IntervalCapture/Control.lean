import CoulombR12.IntervalCapture.Stamp

/-! A common pointwise majorant for the retained and reinserted assignments. -/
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


def Total (F : FlowData a σ) (A : Graph.Settings) (w : Coordinates.Range)
    (a₀ : Specification.Route w H) (l₀ j₂ : Ed a₀.q) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (r₀ v : ℝ) (p₁' : LocalTestParams) (f₀ : LocalEdge P) (U : Volume.Shell a₀.q →
        Config (Ed a₀.q) → ℝ≥0∞) :=
  ∀ t : Times a₀.q, |stamp l₀ r₀ t - centre (edge H hn hc l₀.val)| ≤ span n p₁' →
    pin (stamp l₀ r₀ t) ∈ Icc 0 P.t₁ →
    ∀ L : Volume.Shell a₀.q, Volume.OnShell L a₀.F hn hc →
    ∀ z, Seeds.reads (seat a₀ r₀) P t (boxScaleP0 n v) z →
      Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc *
        ENNReal.ofReal (bill A n p₁' (stamp l₀ r₀ t) (t j₂) * Marks.weight f₀ σ A.Tbar A.A) ≤
        U L (Seeds.extend (internal a₀) (read (internal a₀) (pack t z)))

variable (total : Total F A w a₀ l₀ j₂ hn hc r₀ v p₀' f₀ U)
    (orig : ∀ t ∈ Seeds.useTimes w F.base A d M Z k b hn hc H a₀.free,
      |stamp l₀ r₀ (project a₀.q t) - centre e| ≤ span n p₀' ∧
        pin (stamp l₀ r₀ (project a₀.q t)) ∈ Icc 0 P.t₁)
    (us : u.seat = seat a₀ r₀) (ub : u.upper = U)

include tr reg hit cost adj low sp left right plain total orig us ub ht in
lemma main (big : ¬Moments.Minor w A f₀)
    (L : Volume.Shell a₀.q) (hL : Volume.OnShell L a₀.F hn hc)
    (z) (hz : Seeds.reads u.seat P (project a₀.q t) (boxScaleP0 n v) z) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc *
        ENNReal.ofReal (installment A p₀' s₁ s₂ f₀) ≤
      u.upper L (Seeds.extend (internal a₀) (read (internal a₀) (pack (project a₀.q t) z))) := by
  rw [us] at hz
  rw [ub]
  have a := orig t ht
  have y := IntervalTail.unchanged tr reg hit cost big plain adj (reading reg ht right plain)
    low sp a.1
  apply le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal y) _)
  rw [←see (hn:=hn) (hc:=hc) left] at a
  exact total _ a.1 a.2 _ hL _ hz

include reg hit adj left right plain total orig us ub in
lemma shifted (hs : t (label a₀.q j₂) ∈ Relocate.insideWindow A f₀ s₁ s₂)
    (past : Relocate.Past (clocks w F.base A M a₀ hn hc) (label a₀.q j₂) t
      (Seeds.useTimes w F.base A d M Z k b hn hc H a₀.free))
    (L : Volume.Shell a₀.q) (hL : Volume.OnShell L a₀.F hn hc)
    (z) (hz : Seeds.reads u.seat P (project a₀.q t) (boxScaleP0 n v) z) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc *
        (Relocate.unit F.base A p₀' f₀ * clocks w F.base A M a₀ hn hc (label a₀.q j₂) univ) ≤
      u.upper L (Seeds.extend (internal a₀) (read (internal a₀) (pack (project a₀.q t) z))) := by
  rw [us] at hz
  rw [ub,rate reg right plain]
  obtain ⟨v₀,h⟩ := past.witness
  have a := orig _ h
  have eq : project a₀.q (update t (label a₀.q j₂) v₀) l₀ = project a₀.q t l₀ :=
    update_of_ne (distinct (hn:=hn) (hc:=hc) adj left right) _ _
  unfold stamp at a
  rw [eq] at a
  have y := IntervalTail.replacement hit a.1 hs.1
  refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right y (show 0 ≤ Marks.weight f₀ σ A.Tbar A.A from measureReal_nonneg))) _) ?_
  rw [←see (hn:=hn) (hc:=hc) left] at a
  exact total _ a.1 a.2 _ hL _ hz

end
end CoulombR12.IntervalCapture
