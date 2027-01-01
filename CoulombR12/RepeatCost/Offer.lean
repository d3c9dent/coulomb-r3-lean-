import CoulombR12.RepeatCost.Mask

/-! A common profile controls the last rough pin, including the case of a return edge outside the tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatCost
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
    {F : FlowData a σ}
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
variable {p₂ : Seat a₀} 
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
open FirstEquality (power power_plus power_le)
open Interior (marks overhead)
open Admission (Sources extract origin witnesses Eligible Reaches Active trial valid domain)

open VelocityVolume (area)
open VelocityTest (keptSet)
open Admission (eligible domain_known ready request shift emptyBound)
open CoulombR3.Section2.Background
open Returns Exceptional
attribute [local irreducible] Density.move
variable {τ C₁ : ℝ} {i₀ j₀ u₀ : Fin n} {y₀ z₂ : H.verts}
    {l₀ l₁ : Ed a₀.q}

variable {m : MeasurableSet T₁}
    (acc : Eligible obs cal₀ d M ε k b a₀ o m)
    (init : ∀ x : X₀, ∀ j, x.val j ∈ J₁)
    (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper a₀.q.order) (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (len : a = A.Tbar) (edges : (graphOf a₀).edgeSet.ncard ≤ J₀)
    (term : Graph.Terminal w D Z n) (delta : w.δ' ≤ w.p.deltaStar)
    (ctrl : Control obs cal₀ M C₁ J₀)
    (site : RepeatPins.Place a₀ a₀.ξ.val y y₀ z₂ l₀ l₁ J₀)
    (off : marks a₀ = ∅)
    (validMask : ∀ x t, (x,t) ∈ T₁ → mask obs a₀ y y₀ x)
    (validDates : ∀ x t, (x,t) ∈ T₁ →
      t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc x) H a₀.free)
    (dv : v ≤ 1/100) (dp : d ≤ 1/100)
include acc init r₀ pr width len edges term delta ctrl site off validMask validDates dv dp

theorem offer (L₁ : Volume.Shell a₀.q) :
    ∃ G, MeasurableSet G ∧ extract a₀ '' witnesses obs a₀ v T₁ L₁ ⊆ G ∧
      Interior.innerLaw (Volume.laws w cal₀ A v L₁ a₀.F) (internal a₀) G ≤
        power n (overhead A v) * (RepeatMeasure.price F w A C₁ n * area F w) *
          ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ := by
  have : StandardBorelSpace (Sources a₀) := Admission.standard
  have mf : Measurable (extract a₀) := (Seeds.read_meas _).comp measurable_snd
  have mo : Measurable (origin a₀ a₀.ξ.val) := (measurable_pi_apply _).comp measurable_fst.fst
  refine RepeatVolume.project (o:=o) (β:=β) (chk:=ctrl.chk) (m₁:=m₁) r₀ pr width off site
    ctrl.cp ctrl.sc len edges (Admission.borel len m) mf mo ?_
  intro ξ h₁ g z e p hp
  rcases ξ with ⟨q₁,q,z'⟩
  obtain ⟨⟨⟨x,t⟩,⟨ht,sh⟩,rfl⟩,c⟩ := h₁
  have zz : z' = z := congrArg Prod.fst e
  subst z'
  obtain ⟨teq,low,h₀⟩ := Admission.data c sh (acc x t ht) (init x)
  have eq (j) (u : j ∈ internal a₀) : q j = g j :=
    congrFun (congrArg Prod.snd e) ⟨j,u⟩
  have read₁ : ∀ j ∈ internal a₀, ∃ J, Dates.Reading F.base A w
      (labels obs.hn (obs.hc x) (label a₀.q j)) J d M (q j).1 := by
    intro j mj
    have edge := FirstEquality.mem_label a₀.span j
    have cl := VelocityVolume.plain off mj
    have r := acc x t ht
    have e₁ : (q j).1 = t (label a₀.q j) := congrFun teq j
    rw [e₁]
    exact ⟨a₀.free,Dates.reading r.sample.data (validDates x t ht) edge
      (fun a => cl ((r.compat.dist _ edge).mp a.1))⟩
  have u := ctrl.paths x
  refine ⟨⟨obs.paths x,obs.hn,obs.hc x,q,h₀,eq,?_⟩,obs.paths x,?_⟩
  · rw [obs.initial]; exact hp
  exact RepeatPins.certify (chk:=ctrl.chk) r₀ h₀ delta term ctrl.room low u.facts u.acc ctrl.ray
    off site (validMask x t ht) len dv dp read₁ u.start u.out ctrl.paid (obs.first x)
    u.core u.bd ctrl.repr eq (by rw [obs.initial]; exact hp)

end
end CoulombR12.RepeatCost
