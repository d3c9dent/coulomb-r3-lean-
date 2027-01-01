import CoulombR12.CycleSeat.Fits

/-! Actual shell-by-shell expectation of the chord test, with the original tree charges untouched. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSeat
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]
open CycleBill (Point Bound)
open Specification (omittedIntegral stitch probabilities project_stitch)
open FirstEquality (Rest)
variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)
open Specification (Core twig)
open Spread (actualLayout record loose side spread)
open TreeVolume (pinLaw integrate infR spanR)
open CycleChance (Cover normal)
variable {pair : a₀.J.verts × a₀.J.verts} {G₀ R Q₁ L₀ Y ξ δ₁ p₀ q₀ : ℝ}
  {D₀ : Set PhasePoint} {l : ℕ}
  (ep : 0 < η) (z : Entry obs cal ε η k a₀)

abbrev chart (a₀ : Specification.Route w H) := actualLayout (Seat.zero a₀)
abbrev ring (ch : loose a₀ pair) := Spread.roundTrip a₀.twigs pair.1 pair.2 ch.len

def watch (F : FlowData a σ) (ch : loose a₀ pair) (D₀ : Set PhasePoint) (G₀ δ₁ p₀ q₀ : ℝ)
    (y : Space a₀) :=
  CycleTrim.probe (chart a₀) F (fun _ => 0) pair.1 pair.2 D₀
    (CycleRate.window (ring ch) pair.1 F G₀ δ₁ p₀ q₀) p₀ q₀ (view a₀ y)

lemma watch_m (F : FlowData a σ) (ch : loose a₀ pair) (m : MeasurableSet D₀) :
    Measurable (uncurry (watch F ch D₀ G₀ δ₁ p₀ q₀)) := by
  have h := CycleTrim.probe_m (chart a₀) F (fun _ => 0) pair.1 pair.2 D₀
    (CycleRate.window (ring ch) pair.1 F G₀ δ₁ p₀ q₀) p₀ q₀ m CycleRate.window_m
  exact h.comp (((view_m _).comp measurable_fst).prodMk measurable_snd)

include z in
theorem expected (ch : loose a₀ pair) (g : Setup F w A G₀ R Q₁ ξ v D₀ n)
    (d₀ : 0 < δ₁) (d₂ : δ₁ ≤ 1) (q : CycleRate.Fits n Q₁ p₀ q₀) :
    (∫⁻ y, ∫⁻ t, watch F ch D₀ G₀ δ₁ p₀ q₀ y t ∂volume ∂innerLaw
        (laws w cal A v L a₀.F) (internal a₀)) ≤
      ticket F w A G₀ R Q₁ ξ η k n * ENNReal.ofReal δ₁⁻¹ := by
  have h := g.data _ d₀ d₂
  let w₁ := CycleRate.witness (chart a₀) F pair.1 pair.2 ch.len D₀ G₀ δ₁ p₀ q₀
  have h₁ : Measurable w₁ := CycleRate.witness_m _ _ _ h.m
  refine (law (L:=L) (v:=v) z w₁ h₁).le.trans ?_
  have nn : 1 ≤ (n:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 3) g.sample.big
  exact CycleRate.tree (chart a₀) _ _ ch.len h (size z) g.cap q nn g.sample.rad
    (zero_le_one.trans g.sample.paid) le_rfl
    (fun i => Volume.tariff_meas _ _ _ _ _ _ i.val)
    (fun i => Volume.tariff_fin _ _ _ _ _ _ i.val) (fits z g)

end
end CoulombR12.CycleSeat
