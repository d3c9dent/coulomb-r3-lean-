import CoulombR12.Selection.Mask
import CoulombR12.Selection.Limit

/-! Selecting a finite sector for each nonempty set of admitted times. -/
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

def atMask (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (hp : 0 < (n:ℝ)) (a₀ : Ticket w g H) (l : Masks a₀) :=
  piece obs a₀ l.1 l.2.1.val l.2.2.1.val (decode hp a₀.q a₀.F l.2.2.2)

include opt pay in
theorem cover (hp : 0 < (n:ℝ)) (e : accepted obs ε k a₀ x₁)
    (p : (eligible obs d M k b a₀ x₁).Nonempty) : ∃ l : Masks a₀, atMask obs hp a₀ l x₁ := by
  obtain ⟨m,c,gap⟩ := e
  obtain ⟨t,date⟩ := p
  let J₂ := graph Primitive.full σ A (obs.paths x₁) H
  let J₃ := graph Primitive.reduced σ A (obs.paths x₁) H
  let S := Plain.weakSet F.base A a₀ obs.hn (obs.hc x₁)
  have h : Hit F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃ obs.hn (obs.hc x₁) t :=
    ⟨c,sample opt pay m,Plain.valid _ gap,date,Plain.dense m,⟨_,obs.first x₁,pay.core x₁⟩,
      by rw [obs.initial]; exact pay.fans x₁,rfl,rfl,rfl⟩
  obtain ⟨u,v⟩ := h.graphs opt.prep
  have z := opt.prep.ready.regular
  obtain ⟨l,f⟩ := scales (pay.post x₁).1 z.reg.fine z.reg.narrow z.thresh c hp
  exact ⟨(S,⟨J₂,u⟩,⟨J₃,v⟩,l),rfl,rfl,rfl,f⟩

def baseCost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C : ℝ) (k b r M₀ : ℕ) (a₀ : Ticket w g H) :=
  ENNReal.ofReal (FirstEquality.coefficient w H g) * Ranks.invoice F w A Z v C
    (Pins.variationCap Z (Pins.shifts w.g k b)) k b r M₀ g a₀.q

def due (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C : ℝ) (k b r M₀ : ℕ) (t : Tickets w g n) :=
  if Fintype.card t.1.verts ≤ 101*blockCount n
  then (count w t.2.q : ℝ≥0∞) * baseCost F w A Z v C k b r M₀ t.2 else 0

end
end CoulombR12.Selection
