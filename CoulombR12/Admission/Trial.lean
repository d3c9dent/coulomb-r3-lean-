import CoulombR12.Interior.Pay
import CoulombR12.Interior.Project
import CoulombR12.Seeds.Unchanged

/-! Measurable observations of all representatives of an eligible zero-time event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Admission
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
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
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
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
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

/-- A zero-time reading, with a choice of the side that orders ties. -/
def trial (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (a₀ : Specification.Route w H) (o : Bool) (m : MeasurableSet T₁)
    {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
    (u : ∀ L, Measurable (U L)) : Test a₀ where
  seat := Seat.zero a₀
  fixed := by intros; rfl
  side := o
  event := Prod.map (Subtype.val : X₀ → State n) (id : Pins.Times n → Pins.Times n) '' T₁
  borel := ((MeasurableEmbedding.subtypeVal obs.meas).prodMap MeasurableEmbedding.id).measurableSet_image' m
  upper := U
  meas := u

def emptyBound (a₀ : Specification.Route w H) (_ : Volume.Shell a₀.q) (_ : Config (Ed a₀.q)) :
    ℝ≥0∞ := 0

def Eligible (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (o : Bool) (m : MeasurableSet T₁) :=
  ∀ x t, (x,t) ∈ T₁ → Accepted F w cal₀ A Λ β d M ε D Z k b a₀
    (trial obs a₀ o m (U:=emptyBound a₀) (fun _ => measurable_const))
    obs.hn (obs.hc x) (project a₀.q t)

variable {m : MeasurableSet T₁}
    (acc : Eligible obs cal₀ d M ε k b a₀ o m)

include acc in
theorem valid (u : ∀ L, Measurable (U L)) :
    (trial obs a₀ o m u).Valid obs cal₀ d M ε k b := by
  rintro y s ⟨⟨x,t⟩,h,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x.val,t) = (y,s) from e)
  obtain ⟨c,p,r,f,s,l,b',q⟩ := acc x t h
  exact ⟨x,rfl,c,p,r,f,s,l,b',q⟩

abbrev Sources (a₀ : Specification.Route w H) :=
  (State n × Pins.Times n) × Config (Ed a₀.q)

def witnesses (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (a₀ : Specification.Route w H) (v : ℝ) (T₁ : Set (X₀ × Pins.Times n))
    (L₁ : Volume.Shell a₀.q) : Set (Sources a₀) :=
  {p | p.1 ∈ Prod.map (Subtype.val : X₀ → State n) (id : Pins.Times n → Pins.Times n) ''
      {z : X₀ × Pins.Times n | z ∈ T₁ ∧ Volume.OnShell L₁ a₀.F obs.hn (obs.hc z.1)} ∧
    code a₀.q (boxScaleP0 n v) p.2 =
    code a₀.q (boxScaleP0 n v) (observe (Seat.zero a₀) (p.1.1,project a₀.q p.1.2))}

lemma shell (len : a = A.Tbar) :
    Known fun x => Volume.OnShell L₁ a₀.F obs.hn (obs.hc x) := by
  have s := Draws.book obs len
  unfold Volume.OnShell
  refine Known.each fun j _ => ?_
  have e := fixed_edge obs.hn obs.hc (mem_label a₀.span j)
  have u := s.read.scale_init e
  have r := s.height e
  exact ((Known.le measurable_const u).both (Known.le u measurable_const)).both
    ((Known.const _).imp ((Known.le measurable_const r).both (Known.le r measurable_const)))

lemma code_eq {I : Type} [Countable I] :
    MeasurableEq ((I → ℝ) × PhasePoint × (I → PhasePoint) × (I → Cell)) := by
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  have : StandardBorelSpace Cell := standardBorel_of_polish
  infer_instance

lemma borel (len : a = A.Tbar) (mt : MeasurableSet T₁) :
    MeasurableSet (witnesses obs a₀ v T₁ L₁) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := obs.hn;omega)
  have u := ((MeasurableEmbedding.subtypeVal obs.meas).prodMap
    (MeasurableEmbedding.id (α:=Pins.Times n))).measurableSet_image'
      (mt.inter ((shell (obs:=obs) (a₀:=a₀) (L₁:=L₁) len).comp measurable_fst))
  have p : Measurable (observe (Seat.zero a₀)) := picture_meas np (Seat.zero a₀).meas
  have c := code_meas a₀.q (boxScaleP0 n v)
  have : MeasurableEq (Times a₀.q × PhasePoint × (Ed a₀.q → PhasePoint) × (Ed a₀.q → Cell)) := code_eq
  exact (measurable_fst u).inter (measurableSet_eq_fun (c.comp measurable_snd)
    (c.comp (p.comp ((measurable_fst.fst).prodMk ((project_meas a₀.q).comp measurable_fst.snd)))))

end
end CoulombR12.Admission
