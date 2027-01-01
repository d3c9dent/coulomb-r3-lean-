import CoulombR12.Seeds.Choice

/-! Measurability of a weighted integral for a state-dependent family of finite clock laws. -/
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

lemma weighted {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : X → Measure Y}
    [∀ x, IsFiniteMeasure (μ x)] (h : Draws.Family μ) {f : X × Y → ℝ≥0∞}
    (m : Measurable f) : Measurable (fun x => ∫⁻ y, f (x,y) ∂μ x) := by
  refine @Measurable.ennreal_induction (X × Y) _
    (fun f => Measurable (fun x => ∫⁻ y, f (x,y) ∂μ x)) ?_ ?_ ?_ f m
  · intro c R mr
    have z : Measurable (fun x => c * μ x (Prod.mk x ⁻¹' R)) :=
      measurable_const.mul (Draws.section_measure h mr)
    convert z using 1
    funext x
    have t : MeasurableSet (Prod.mk x ⁻¹' R) := mr.preimage (measurable_const.prodMk measurable_id)
    rw [←setLIntegral_const,← lintegral_indicator t]
    rfl
  · intro f g _ mf _ a b
    convert a.add b using 1
    funext x
    exact lintegral_add_left (mf.comp (measurable_const.prodMk measurable_id)) _
  intro f mf mon a
  convert Measurable.iSup a using 1
  funext x
  simpa only [iSup_apply] using lintegral_iSup (μ:=μ x)
    (f:=fun i y => f i (x,y))
    (fun i => (mf i).comp (measurable_const.prodMk measurable_id))
    (fun _ _ e y => mon e (x,y))

def portion (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (M : ℝ) (a₀ : Specification.Route w H)
    (R : Set (State n × Times a₀.q)) (f : State n × Times a₀.q → ℝ≥0∞) (y : State n) :=
  ∫⁻ v, R.indicator f (y,v) ∂Measure.pi (Draws.kernel obs M a₀.i a₀.q y)

lemma portion_meas (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (M : ℝ) (l : a = A.Tbar) (mr : MeasurableSet R) (mf : Measurable f) :
    Measurable (portion obs M a₀ R f) :=
  weighted (Draws.product (μ:=Draws.kernel obs M a₀.i a₀.q)
    (Draws.kernel_meas obs M a₀.i a₀.span l)) (mf.indicator mr)

end
end CoulombR12.Seeds
