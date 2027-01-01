import CoulombR12.Selection.Compare
import CoulombR12.Selection.Total

/-! Markov bound at a fixed rank for the actual observation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Selection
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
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
    {a₀ : Ticket w g H}


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}

open Plain (Compatible Dense Options Hit Joint)
open FirstEquality (Known forget boundAt)
open Draws (kernel sectionMass)
open scoped CoulombR12.Volume
variable {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}


variable (opt : Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁) (pay : Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ J₁ obs)

include opt pay in
theorem markov (ts : Pruning.Tests w β k) (small : Pruning.SmallTrees w D Z k n)
    (du : D ≤ 1) (s : g < 5*w.K) :
    Volume.iid F.base (Fin n) (Subtype.val '' {x | equality obs g x}) ≤
      (∑ t : Tickets w g n, due F w A Z v C k b r M₀ t) / ENNReal.ofReal (boundAt w n g / 2) := by
  choose f m l e using (fun t : Tickets w g n => total opt pay du t)
  let G := fun y => ∑ t, f t y
  have mf : Measurable G := Finset.measurable_sum _ (fun _ _ => m _)
  have nn : 0 < (n:ℝ) := by linarith [opt.n₃]
  have p : 0 < boundAt w n g/2 := by unfold boundAt; positivity
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div mf.aemeasurable
    (ENNReal.ofReal_pos.mpr p).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ?_ _))
  · filter_upwards [ae_all_iff.mpr e] with y hy
    rintro ⟨z,eq,rfl⟩
    exact compare opt pay ts small s eq (fun t => f t z.val)
      (fun H a c => hy ⟨H,a⟩ z rfl c)
  unfold G
  rw [lintegral_finsetSum _ (fun _ _ => m _)]
  exact Finset.sum_le_sum fun _ _ => l _

end
end CoulombR12.Selection
