import CoulombR12.Draws.Laws

/-! Borel extension of the retained product measure from the observation domain to all initial states. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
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

open TreeVolume (project)
open FirstEquality (forget project_core project_meas)
open Chords (clock)
open scoped CoulombR12.Volume
variable {E : Set (State n × Pins.Times n)} {R : Set (State n × Times q₀)}
    {z₁ : State n} {V : Set (Pins.Times n)}


open FirstEquality (Paths Fixed Known fixed_edge fixed_label)
open Passages.Angles (centre impact duration angle)
open Passages.Individual (signal magnitude Isolated)
variable {X Y₁ : Type} [MeasurableSpace X] [MeasurableSpace Y₁]
    {P₀ : X → GroupSystem n} {e : (x : X) → LocalEdge (P₀ x)}
    {c₁ : ∀ x, (P₀ x).cls = fun _ => 0} {t₀ u₀ : X → ℝ}



variable {X₀ : Set (State n)} (obs : Monitor.Observation F w A D Z Λ z₀ β X₀)

lemma book (len : a = A.Tbar) : Book F A obs.paths := by
  refine ⟨⟨obs.hn,fun x => (obs.first x).orbit.physical,fun x => (obs.first x).first.mem.2,
    ?_,?_⟩,len,?_⟩
  · simp only [obs.initial]; exact measurable_subtypeVal
  · simp only [←obs.stop]; exact obs.clock.comp measurable_subtypeVal
  intro x
  rw [obs.initial]
  exact (obs.first x).orbit

def kernel (M : ℝ) (i : ℕ) (q : Branch H) (x : State n) (j : Ed q) : Measure ℝ :=
  if hx : x ∈ X₀ then
    Dates.fresh F.base A w i M (edge H obs.hn (obs.hc ⟨x,hx⟩) j.val) else 0

lemma assigned (M : ℝ) (i : ℕ) (q : Branch H) (x : X₀) (j : Ed q) :
    kernel obs M i q x.val j = Dates.fresh F.base A w i M (edge H obs.hn (obs.hc x) j.val) := by
  simp only [kernel,dite_eq_left x.property]

lemma actual (M : ℝ) (i : ℕ) (q : Branch H) (x : X₀) :
    Volume.Actual F.base A w i M q (kernel obs M i q) obs.hn (obs.hc x) := by
  intro j
  rw [obs.initial,assigned]

instance kernel_fin (M : ℝ) (i : ℕ) (q : Branch H) (x : State n) (j : Ed q) :
    IsFiniteMeasure (kernel obs M i q x j) := by
  unfold kernel; split
  next hx => exact Dates.fresh_finite (obs.first ⟨x,hx⟩).setup.toSetup F.base A w _ _ _
  infer_instance

lemma kernel_meas (M : ℝ) (i : ℕ) (s : q₀.tree ≤ H.coe) (len : a = A.Tbar)
    (j : Ed q₀) : Family fun x => kernel obs M i q₀ x j := by
  intro U m
  have h := (book obs len).fresh (fixed_edge obs.hn obs.hc (mem_label s j)) w i M U m
  convert h.dite (g:=fun _ => 0) measurable_const obs.meas using 1
  funext x
  by_cases y : x ∈ X₀ <;> simp [kernel,y,label,PinMoment.edge]

def sectionMass (M : ℝ) (i : ℕ) (q : Branch H) (R : Set (State n × Times q)) (x : State n) :=
  Measure.pi (kernel obs M i q x) (Prod.mk x ⁻¹' R)

theorem measurable (M : ℝ) (i : ℕ) (s : q₀.tree ≤ H.coe) (len : a = A.Tbar)
    (mr : MeasurableSet R) : Measurable (sectionMass obs M i q₀ R) :=
  section_measure (product (μ:=kernel obs M i q₀) (kernel_meas obs M i s len)) mr

theorem payment (M : ℝ) (i : ℕ) (mr : MeasurableSet R) :
    (∫⁻ x, sectionMass obs M i q₀ R x ∂Volume.iid F.base (Fin n)) =
      Volume.payment F.base (kernel obs M i q₀) R 1 := by
  apply lintegral_congr
  intro x
  have e : MeasurableSet (Prod.mk x ⁻¹' R) :=
    mr.preimage (measurable_const.prodMk measurable_id)
  rw [sectionMass,← lintegral_indicator_one e]
  rfl

end
end CoulombR12.Draws
