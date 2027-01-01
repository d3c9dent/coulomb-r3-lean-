import CoulombR12.Draws.Masks
import CoulombR12.Draws.Kernel

/-! Projection from a measurable subset of the stopped state and all the original graph times. -/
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


structure Survey (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z c₀ d₁ D₁ : ℝ) (k m₁ M₀ : ℕ) (J₁ : Set PhasePoint)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) : Prop where
  post : ∀ x, Dates.Ready cal₀ A w.p Λ d M (obs.paths x) ∧
    Dates.Both F.base A w (labels obs.hn (obs.hc x)) obs.hn k d M ε D Z
  core : ∀ x : X₀, ∀ i, x.val i ∈ Initial.inner F S₀ n
  init : ∀ x : X₀, ∀ i, x.val i ∈ J₁
  fans : ∀ x : X₀, Fan.AllPrefixes F A w.C (monitor F S₀ c₀ d₁ D₁ m₁ n) M₀ x.val

def selected (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) (ε : ℝ) (H : Full n) (x : X₀) :=
  H ∈ Pins.underlying (Extraction.pool w F.base A ε D Z (obs.paths x).t₁
    obs.hn (labels obs.hn (obs.hc x)) ⊥ (Extraction.simple w n))

def accepted (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) (ε : ℝ) (k : ℕ) (a₀ : Ticket w g H) (x : X₀) :=
  selected obs ε H x ∧ Compatible w F.base A k obs.hn (obs.hc x) a₀ ∧
    Extraction.Gap F.base A w (labels obs.hn (obs.hc x)) H a₀.i

def eligible (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) (d M : ℝ) (k b : ℕ) (a₀ : Ticket w g H) (x : X₀) :=
  Dates.admitted F.base A w (labels obs.hn (obs.hc x)) H k b d M Z a₀.request obs.hn

def piece (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) (a₀ : Ticket w g H) (S : Finset (Ed a₀.q))
    (J₂ J₃ : SimpleGraph H.verts) (L₁ : Volume.Shell a₀.q) (x : X₀) :=
  S = Plain.weakSet F.base A a₀ obs.hn (obs.hc x) ∧
    J₂ = graph Primitive.full σ A (obs.paths x) H ∧
    J₃ = graph Primitive.reduced σ A (obs.paths x) H ∧
    Volume.OnShell L₁ a₀.F obs.hn (obs.hc x)

def source (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) (d M ε : ℝ) (k b : ℕ) (a₀ : Ticket w g H)
    (S : Finset (Ed a₀.q)) (J₂ J₃ : SimpleGraph H.verts) (L₁ : Volume.Shell a₀.q) :=
  Prod.map (Subtype.val : X₀ → State n) (id : Pins.Times n → Pins.Times n) ''
    {p | accepted obs ε k a₀ p.1 ∧ piece obs a₀ S J₂ J₃ L₁ p.1 ∧ p.2 ∈ eligible obs d M k b a₀ p.1}

theorem measurable (len : a = A.Tbar) :
    MeasurableSet (source obs d M ε k b a₀ S J₂ J₃ L₁) := by
  have h := Draws.book obs len
  have p : Known (accepted obs ε k a₀) :=
    (h.pool obs.hn obs.hc w ε D Z ⊥ H (Extraction.simple w n)).both
      ((h.compat (hn:=obs.hn) (c:=obs.hc) a₀ k).both (h.gap obs.hn obs.hc w H a₀.i))
  have y : Known (piece obs a₀ S J₂ J₃ L₁) :=
    (h.weakSet (hn:=obs.hn) (c:=obs.hc) a₀ S).both ((h.hard H Primitive.full J₂).both
      ((h.hard H Primitive.reduced J₃).both (h.onShell (hn:=obs.hn) (c:=obs.hc) a₀ L₁)))
  have q : Known fun z : X₀ × Pins.Times n => z.2 ∈ eligible obs d M k b a₀ z.1 :=
    (h.along Prod.fst measurable_fst).admitted obs.hn (fun z => obs.hc z.1) w H measurable_snd
      k b d M Z a₀.request (by simp [Ticket.request])
  exact ((MeasurableEmbedding.subtypeVal obs.meas).prodMap MeasurableEmbedding.id).measurableSet_image'
    ((p.comp measurable_fst).both ((y.comp measurable_fst).both q))

variable (opt : Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁) (pay : Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ J₁ obs)
include opt pay in
lemma sample (m : selected obs ε H x₁) :
    Response.Sample F w cal₀ A Λ β d M ε D Z H obs.hn (obs.hc x₁) := by
  have h := obs.first x₁
  exact ⟨⟨_,_,obs.good x₁,h⟩,(pay.post x₁).1,
    Extraction.certified ⟨h.setup.toSetup,⟨h.pos.le,le_rfl⟩,(h.endpoint opt.prep.delta opt.prep.term).1⟩ m⟩

include opt pay in
theorem joint (sub : R ⊆ forget a₀.q '' source obs d M ε k b a₀ S J₂ J₃ L₁) :
    Joint F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ J₁ a₀ S J₂ J₃ L₁ obs.τ
      (kernel obs M a₀.i a₀.q) R := by
  intro y u z
  obtain ⟨_,⟨⟨x,t⟩,⟨⟨m,c,gap⟩,⟨e,h₂,h₃,h₄⟩,date⟩,rfl⟩,l⟩ := sub z
  change (x.val,project a₀.q t) = (y,u) at l
  cases l
  refine ⟨obs.paths x,obs.hn,obs.hc x,t,obs.initial x,obs.stop x,rfl,
    ⟨c,sample opt pay m,Plain.valid _ gap,date,Plain.dense m,⟨_,obs.first x,pay.core x⟩,?_,
      e,h₂,h₃⟩,Draws.actual obs _ _ _ x,h₄,?_⟩
  · rw [obs.initial]; exact pay.fans x
  rw [obs.initial]; exact pay.init x

end
end CoulombR12.Selection
