import CoulombR12.Admission.Accepted
import CoulombR12.Admission.Route

/-! Recover the seed permit and the sample directly from the measurable tests. -/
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

variable {mask : X₀ → Prop} {m : MeasurableSet T₁}
    (pr : Proper a₀.q.order) (cut : a₀.cut = none)
    (ep : η ≤ w.p.nu)
    (term : Graph.Terminal w D Z n)
    (delta : w.δ' ≤ w.p.deltaStar)
    (reg : ∀ x : X₀, Dates.Ready cal₀ A w.p Λ d M (obs.paths x))

include pr cut ep in
lemma compat (h : ready obs ε η k a₀ x₁) :
    Compatible w F.base A β k obs.hn (obs.hc x₁) a₀ := by
  obtain ⟨m,⟨con,sz,stop⟩,_,res,dis,main⟩ := h
  have e := (obs.first x₁).setup.size
  refine ⟨res,⟨⟨graphOf a₀,η,ep,?_⟩,?_,?_⟩,pr,dis,main⟩
  · rw [e]
    exact ⟨.refl,stop,le_rfl,con,sz,
      le_add_of_nonneg_right (mul_nonneg (by positivity) w.ha.le)⟩
  · rw [e]
    simpa only [neg_mul,graphOf] using (Seeds.mem m).2.2
  intro j u
  rw [cut] at u
  contradiction

include term delta reg in
lemma sample (h : ready obs ε η k a₀ x₁) :
    Response.Sample F w cal₀ A Λ β d M ε D Z H obs.hn (obs.hc x₁) := by
  have s := obs.first x₁
  exact ⟨⟨_,_,obs.good x₁,s⟩,reg x₁,
    Extraction.certified ⟨s.setup.toSetup,⟨s.pos.le,le_rfl⟩,(s.endpoint delta term).1⟩ h.1⟩

def domain (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (d M ε η : ℝ) (k b : ℕ) (a₀ : Specification.Route w H) (mask : X₀ → Prop) :=
  {z : X₀ × Pins.Times n | mask z.1 ∧ ready obs ε η k a₀ z.1 ∧
    z.2 ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.1) H a₀.free}

lemma domain_known (len : a = A.Tbar) (u : Known mask) :
    MeasurableSet (domain obs d M ε η k b a₀ mask) := by
  have s := Draws.book obs len
  have mt := (s.along (Prod.fst (β:=Pins.Times n)) measurable_fst).admitted obs.hn
    (fun z => obs.hc z.1) w H measurable_snd k b d M Z a₀.free (by simp [Specification.Route.free])
  exact (u.comp measurable_fst).both
    (((ready_known (obs:=obs) len a₀ ε η k).comp measurable_fst).both mt)

include pr cut ep term delta reg in
theorem eligible (m : MeasurableSet (domain obs d M ε η k b a₀ mask)) :
    Eligible obs cal₀ d M ε k b a₀ false m := by
  rintro x t ⟨_,h,date⟩
  exact accepted (compat pr cut ep h) cut (sample term delta reg h) h.2.2.1 date

end
end CoulombR12.Admission
