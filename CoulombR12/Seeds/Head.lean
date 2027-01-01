import CoulombR12.Seeds.Growth
import CoulombR3.Section3.SeedOmitted

/-! The specified cap cancels before the remaining exterior factors are bounded. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open Passages.Graph (sums)
open Chords (clock headCost loss)
open FirstEquality (power power_plus power_le power_zero power_one power_times)
open Specification (omittedIntegral probabilities stitch)
variable {u : ℝ} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {J₀ : H.coe.Subgraph} {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {U₀ : Set (Times a₀.q)} {e₁ : Sym2 (Fin n)}
    (sch : Dates.Schedule cal A w.p d M P)
    (c : Compatible w B A β k hn hc a₀)
    (zeta : A.ζ = w.ζ)

def slope (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (l₀ : Sym2 (Fin n) → LocalEdge P) (D₀ : Full n) :=
  tilt29 n w.α (Extraction.index B A l₀ D₀)

def bill (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (l₀ : Sym2 (Fin n) → LocalEdge P) (D₀ H : Full n) :=
  Pins.retainedCost (flags B A.ψ l₀) (slope w B A l₀ D₀) ((n:ℝ)^A.ζ)
    (sums B A l₀ P.t₁) H / Extraction.massOf B A P.t₁ l₀ D₀

include sch in
lemma bill_nn : 0 ≤ bill w B A l₀ D₀ H := by
  have p : 0 ≤ Extraction.massOf B A P.t₁ l₀ D₀ :=
    mul_nonneg (capFactor_pos ..).le (Finset.prod_nonneg fun j _ =>
      (sch.setup.total_pos B A (l₀ j) ⟨sch.date.le,le_rfl⟩).le)
  unfold bill Pins.retainedCost Pins.outerWeight
  exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg
    (by unfold slope tilt29; positivity) (capFactor_pos ..).le)) p

def head (w : Coordinates.Range) (a₀ : Specification.Route w H) :=
  (40:ℝ≥0∞)^H.edgeSet.ncard * power n ((w.α+w.ζ)*extra a₀)

include c sch zeta in
lemma cap :
    ENNReal.ofReal (capFactor ((n:ℝ)^A.ζ) (sums B A (labels hn hc) P.t₁) H *
      (∏ e ∈ omitted a₀.q, sums B A (labels hn hc) P.t₁ e) /
       Extraction.massOf B A P.t₁ (labels hn hc) (graphOf a₀)) ≤
    loss n w.ζ (outside a₀.q a₀.J).card *
      Restriction.inverse B A a₀.q (inside a₀.q a₀.J) hn hc := by
  have s : Ordering.Result w B A k a₀.i hn hc (.specified a₀.J a₀.ξ a₀.cut) a₀.q := c.res
  have b := Chords.lemma_cancelA sch.setup sch.date.le a₀.slot
    (β:=β) (show Ordering.Permit w B A β k hn hc (.specified a₀.J a₀.ξ a₀.cut) from c.seed) s
  dsimp only at b
  rw [sch.size] at b
  rw [graphOf,Extraction.massOf,zeta,omitted,←show Reduction.edges (a₀.J.map H.hom) =
    (Set.toFinite (a₀.J.map H.hom).edgeSet).toFinset from rfl,b,Chords.inverse_eq sch]
  have nn : ∀ j, 0 ≤ sums B A (labels hn hc) P.t₁ j :=
    fun j => (sch.setup.total_pos B A _ ⟨sch.date.le,le_rfl⟩).le
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ => le_min (nn e) (by positivity))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Chords.exterior_le n w.ζ _ nn)) _

include c in
lemma overhead :
    headCost B A (labels hn hc) H (slope w B A (labels hn hc) (graphOf a₀)) *
      loss n w.ζ (outside a₀.q a₀.J).card ≤ head w a₀ := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have np := zero_lt_one.trans_le nn
  rw [headCost,c.rank,slope,tilt29,Nat.cast_add,add_sub_cancel_left,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    mul_assoc,head,add_mul,power_plus np]
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  have l : (outside a₀.q a₀.J).card ≤ extra a₀ := by
    rw [outer]; exact Nat.le_add_right ..
  exact power_le nn (mul_le_mul_of_nonneg_left (by exact_mod_cast l)
    (by linarith [w.hz,w.p.hlam_pos]))

end
end CoulombR12.Seeds
