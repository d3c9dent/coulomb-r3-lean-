import CoulombR12.RepeatCost.Book
import CoulombR12.VelocityCost.Cost

/-! R12 Proposition p:repeatloc. The probability uses the original iid launch with the prescribed initial events. -/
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

open Returns (returnCondition)
open Budget (launch)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₂)
    (u : Seeds.Inputs F w cal₀ A Λ d ε D Z β v η k b)
    (hw : returnCondition W₀ F.toDensity) (terms : Terms w A θ v η τ d)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)

    (trees : ∀ᶠ n in atTop, Pruning.SmallTrees w D Z (lim w.g k η) n)

include par u hw terms safe ranked cheap slack trees in
theorem proposition_repeatloc :
    Monitor.Charge F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁) β
      (launch F S₀ G₂ J₅) Event := by
  refine Seeds.charge_test u par safe terms.vp cheap terms.pos slack ?_ ranked
  filter_upwards [eventually_ge_atTop (1:ℝ)] with M m
  have t := u.std
  have p := FullMark.prices w cal₀ 2 S₀ hw t.tight (zero_le_one.trans m) terms.vp.le terms.tail
  have g := t.reg
  obtain ⟨_,_,acc⟩ := Primitive.accurate Primitive.full F w A
  filter_upwards [u.prep M m, Rays.ready F cal₀ w A t.supply g.bar terms.r.small g.tol.ge
    t.slots.support (zero_le_one.trans m),eventually_ge_atTop (0:ℝ)] with C z ray cp
  refine ⟨4,budget F w A k η,0,0,by norm_num,nn ..,?_⟩
  filter_upwards [z 2 (by norm_num) 1 le_rfl,safe,p,ray,acc,trees,
    Comparison.checks F S₀ par.cp.cp par.dn.le par.dl (le_refl 0),RepeatPins.cap F,
    RepeatHit.size F w (lim w.g k η),RepeatMeasure.readyFee F w A C,
    Comparison.controls F w A t.supply,Binned.bounded F w A t.delta,Repeated.outbound F w A t.delta,
    tendsto_natCast_atTop_atTop.eventually (MixedPins.enough cal₀ g.fine),VelocityTest.logs w.p A.ap]
    with n pr use prices y ac tree chk cap sc fee ct bd out room lg X₀ obs _ panel growth
  have term : Graph.Terminal w D Z n := panel.opt.prep.term
  have ctrl : Control obs cal₀ M C (lim w.g k η) := by
    refine ⟨chk,par.rep,cap,sc,cp,y,room,?_⟩
    intro x
    have s := (obs.good x).start
    have h := obs.first x
    refine ⟨s,?_,(ac h s t.delta term).1,ct h s t.delta term,bd h s term,out h s term⟩
    rw [obs.initial]
    exact panel.survey.core x
  have fr : Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C C θ η τ k b m₁ r M₀ (J₅ n) obs :=
    ⟨terms,t.len,panel,(pr term _ (VelocityCost.intersect use _)).ready,prices _ inter_subset_right,
      growth,ctrl,fee,tree,lg⟩
  exact suffices_test fr

end
end CoulombR12.RepeatCost
