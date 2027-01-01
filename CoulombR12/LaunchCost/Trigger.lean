import CoulombR12.LaunchCost.Paid
import CoulombR12.Flight.Hit

/-! Grow the actual launch tree. The heavy edge and its pin are selected only at this step. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchCost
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
     {q₀ : Branch H}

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
variable  {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)}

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
open Flight (Fails Light cost gap endpoint little Billed tolerance)
open Monitor (h₀)
open LaunchTest (fine coarse)
open Admission (Result Active Reaches domain)
open FirstEquality (power power_plus power_le fixed_label)
variable {i₀ j₀ : Fin n} {χ : ℝ} {E₁ : Set PhasePoint} {c c₁ : ℝ}
    {j₂ : Ed a₀.q} {m : ℕ}
attribute [local irreducible] Density.move

variable {t₂ : Option (Fin m)} {e : Sym2 (Fin n)} {u : Test a₀}

def occurs (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (x : X₀) (i : Fin n) (t : Option (Fin m)) :=
  match t with
  | none => Fails F S₀ c₀ d₁ D₁ m₁ (start obs x) i (obs.paths x).t₁ (coarse n)
  | some j => middle obs i (endpoint (j.val+1)) x

def Trigger (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (m : ℕ) (x : X₀) :=
  ∃ (i : Fin n) (t : Option (Fin m)) (I : Full n) (e : Sym2 (Fin n)), occurs obs x i t ∧
    Flight.Tree F A (labels obs.hn (obs.hc x)) i (index t) I e

lemma trigger (dn : 0 ≤ D₁) (g : endpoint m = 1-h₀)
    (lo : ∀ i, Light (obs.paths x₁) σ A i little →
      ¬Fails F S₀ c₀ d₁ D₁ m₁ (start obs x₁) i (obs.paths x₁).t₁ (fine n))
    (h : obs.launch x₁) : Trigger obs m x₁ := by
  obtain ⟨i,⟨j,l,f,I,e,z⟩|⟨f,I,e,z⟩⟩ := Flight.cases (obs.first x₁) dn g lo h
  · exact ⟨i,some j,I,e,⟨l,f⟩,z⟩
  exact ⟨i,none,I,e,f,z⟩

lemma nonneg (t : Option (Fin m)) : 0 ≤ index t :=
  le_trans (by norm_num [little,Flight.gap]) (lower t)

variable (fr : Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C θ η c c₁ k b m₁ r M₀ J₁ obs)
include fr

theorem grow (tr : Flight.Tree F A (labels obs.hn (obs.hc x₁)) i₀ (index t₂) I₀ e) :
    ∃ D₀, Seeds.Grown w F.base A β η k (labels obs.hn (obs.hc x₁)) I₀ D₀ := by
  have p := obs.first x₁
  have a := fr.pay.opt.prep
  have d := Flight.seed p tr (nonneg t₂) fr.terms.steps
  exact fr.growth ⟨p.setup.toSetup,⟨p.pos.le,le_rfl⟩,(p.endpoint a.delta a.term).1⟩
    fr.ready.regular.reg.positive.le _ d

theorem qualify (cut : a₀.cut = none) (co : Compatible w F.base A β k obs.hn (obs.hc x₁) a₀)
    (gr : Seeds.Grown w F.base A β η k (labels obs.hn (obs.hc x₁)) I₀ (graphOf a₀))
    (tr : Flight.Tree F A (labels obs.hn (obs.hc x₁)) a₀.ξ.val.val (index t₂) I₀ e)
    (h : occurs obs x₁ a₀.ξ.val.val t₂) :
    mask obs a₀ t₂ x₁ ∧ Restriction.corrected F.base A a₀.q a₀.F (internal a₀)
      obs.hn (obs.hc x₁) ≤ power n (cost w - index t₂) := by
  have f := fr.terms
  have p := obs.first x₁
  have a := fr.pay.opt.prep
  refine ⟨?_,Flight.bill p tr f.caps f.fresh co cut gr (nonneg t₂) (f.zeta.trans_le (lower t₂))⟩
  cases t₂ with
  | some j => exact h
  | none =>
    have z : w.ζ < 7/10 := f.zeta.trans (by norm_num [little,Flight.gap])
    obtain ⟨kept,hit⟩ := Flight.hit p co cut gr a.delta a.term fr.trees
      (f.cheap.trans (by norm_num)) z tr f.thin
    rw [VelocityTest.keptSet,←Chords.inside_image] at kept
    obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp kept
    exact ⟨h,j,m,tr.heavy,hit⟩

end
end CoulombR12.LaunchCost
