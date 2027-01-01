import CoulombR12.Selection.Limit

/-! Retention with an actual valid request for each graph in the pool. -/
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

def pool (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (ε : ℝ) (x : X₀) :=
  Pins.underlying (Extraction.pool w F.base A ε D Z (obs.paths x).t₁
    obs.hn (labels obs.hn (obs.hc x)) ⊥ (Extraction.simple w n))

def number (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (x : X₀) (H : Full n) := Pins.rankH (flags F.base A.ψ (labels obs.hn (obs.hc x))) H

def equality (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (g : ℕ) (x : X₀) :=
  Graph.rank F.base A D Z obs.hn (labels obs.hn (obs.hc x)) g (obs.paths x).t₁ = boundAt w n g

lemma low (m : H ∈ pool obs ε x₁) : number obs x₁ H < w.g := by
  obtain ⟨X,⟨_,u,_⟩,rfl⟩ := (Pins.underlying_iff _ _).mp m
  exact u

variable (ts : Pruning.Tests w β k) (small : Pruning.SmallTrees w D Z k n)
include opt pay ts small in
theorem keep (s : g < 5*w.K) (eq : equality obs g x₁) :
    ∃ T : Full n → Pins.Request n,
      (∀ H ∈ pool obs ε x₁, ∃ a₀ : Ticket w (number obs x₁ H) H,
        accepted obs ε k a₀ x₁ ∧ T H = a₀.request) ∧
      boundAt w n g / 2 ≤ ∑ H ∈ pool obs ε x₁,
        amount obs d M k b g H (T H) x₁ := by
  obtain ⟨slot,times⟩ := (pay.post x₁).2.equality g s eq
  have t : ∀ H ∈ pool obs ε x₁, ∃ a₀ : Ticket w (number obs x₁ H) H,
      accepted obs ε k a₀ x₁ := by
    intro H h
    obtain ⟨chosen,i,hi,gap⟩ := slot H h
    have z := opt.prep
    have r := z.ready.regular
    have a := Ordering.assets ts hi (obs.good x₁) (obs.first x₁) z.delta z.term small
      (Ordering.room_nn w r.reg.room) z.ready.tiny chosen
    have y := r.data.lane _ hi (pay.post x₁).1 ((sample opt pay h).tests _ hi)
    obtain ⟨a₀,m,c⟩ := Plain.ticket a y opt.bounds rfl (low h)
    exact ⟨a₀,h,c,m.symm ▸ gap⟩
  choose f hf using t
  let T := fun H => if m : H ∈ pool obs ε x₁ then (f H m).request
    else (⟨0,∅,fun _ => univ,∅⟩ : Pins.Request n)
  have t' (H) (h : H ∈ pool obs ε x₁) : T H = (f H h).request := dite_eq_left h
  refine ⟨T,fun H h => ⟨f H h,hf H h,t' H h⟩,?_⟩
  exact (times k b T (fun H h => (t' H h).symm ▸ Plain.valid _ (hf H h).2.2)).2

end
end CoulombR12.Selection
