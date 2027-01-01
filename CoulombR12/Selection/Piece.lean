import CoulombR12.Selection.Charge

/-! Integral of the measurable majorant on a single sector. -/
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
theorem one (a₀ : Ticket w g H) (S : Finset (Ed a₀.q)) (J₂ J₃ : SimpleGraph H.verts)
    (L₁ : Volume.Shell a₀.q) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻y, f y ∂Volume.iid F.base (Fin n)) ≤
        ENNReal.ofReal (FirstEquality.coefficient w H g) * Ranks.invoice F w A Z v C
          (Pins.variationCap Z (Pins.shifts w.g k b)) k b r M₀ g a₀.q ∧
      ∀ᵐ y ∂Volume.iid F.base (Fin n), ∀ x : X₀, x.val=y → accepted obs ε k a₀ x →
        piece obs a₀ S J₂ J₃ L₁ x → ENNReal.ofReal (amount obs d M k b g H a₀.request x) ≤ f y := by
  have len := opt.prep.lim.length
  have e : MeasurableSet (source obs d M ε k b a₀ S J₂ J₃ L₁) := measurable len
  obtain ⟨R,mr,sub,ae⟩ := Draws.select F.base a₀.q e
  have q := Draws.measurable obs M a₀.i a₀.span len mr
  let p := ENNReal.ofReal (FirstEquality.coefficient w H g)
  refine ⟨fun y => p*sectionMass obs M a₀.i a₀.q R y, measurable_const.mul q,?_,?_⟩
  · rw [lintegral_const_mul _ q,Draws.payment obs M a₀.i mr]
    exact mul_le_mul_right (Plain.integral opt (joint opt pay sub) obs.clock mr) _
  filter_upwards [ae] with y c
  rintro x rfl h v
  exact charge pay opt.prep.ready.regular.reg.inheritZ h v mr c

end
end CoulombR12.Selection
