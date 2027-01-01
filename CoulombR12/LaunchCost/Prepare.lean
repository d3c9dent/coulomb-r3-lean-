import CoulombR12.LaunchCost.Frame
import CoulombR12.Seeds.Charge

/-! Uniform launch tests. The radius two bound uses an independent instance of the preparation lemma. -/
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
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F}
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

open Returns (returnCondition)
open Budget (launch)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₂)
    (u : Seeds.Inputs F w cal₀ A Λ d ε D Z β v η k b)
    (hw : returnCondition W₀ F.toDensity) (terms : Terms w A θ v η k)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (trees : ∀ᶠ n in atTop, Pruning.SmallTrees w D Z (lim w.g k η) n)

include par in
lemma layers : Flight.Safe F S₀ c₀ :=
  fun n z p => (par.cp.valid n 3 (by decide) z p).2

lemma tiny (t : ExteriorBounds.Regime w cal₀ A) (sm : A.ψ ≤ 0.00000000001) :
    w.γ < Flight.precision := by
  unfold Flight.precision; linarith [t.gamma]

include par u hw terms safe trees in
theorem prepare (r : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ C : ℝ in atTop,
    ∃ c c₁ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {X₀ : Set (State n)}
      (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
      Seeds.Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v 1 C 1 η k b m₁ r M₀ (J₅ n) obs →
      Seeds.Growth w D Z β η k n →
      Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C θ η c c₁ k b m₁ r M₀ (J₅ n) obs := by
  have t := u.std
  have g := t.reg
  have cp := par.cp.cp
  have sm : 100*A.ψ ≤ 1/3 := by linarith [terms.small]
  obtain ⟨c₁,p₁,md⟩ := Flight.medium hw (layers par) (tiny g terms.small) t.delta cp par.dn.le
    par.dp m₁ A
  obtain ⟨_,_,acc⟩ := Primitive.accurate Primitive.full F w A
  filter_upwards [eventually_ge_atTop (1:ℝ)] with M m
  have mp := zero_le_one.trans m
  filter_upwards [u.prep M m, Rays.ready F cal₀ w A t.supply g.bar sm g.tol.ge t.slots.support mp,
    Unforced.beam F w A t.supply g.bar mp,eventually_ge_atTop (0:ℝ)] with C z y e cpos
  obtain ⟨c,p,q⟩ := Unforced.screen hw (layers par) w cp par.dn.le par.dp m₁ cpos
  refine ⟨c,c₁,?_⟩
  filter_upwards [z 2 (by norm_num) 1 le_rfl,safe,y,e,q,md,acc,trees,
    CoulombR12.Comparison.controls F w A t.supply] with n r₁ safe₁ y₁ e₁ q₁ md₁ ac₁ tree₁ ct X₀ obs pay grown
  have term : Graph.Terminal w D Z n := pay.opt.prep.term
  refine ⟨terms,t.len,cp,par.dn.le,p.le,p₁.le,pay,(r₁ term _ safe₁).ready,ct,?_,y₁,e₁,q₁,?_,grown,tree₁⟩
  · exact fun x => (ac₁ (obs.first x) (obs.good x).start t.delta term).1
  intro χ l g
  obtain ⟨E,h,o⟩ := md₁ χ l g
  exact ⟨E,h,fun x i h => o (obs.first x) (obs.good x).start term i (pay.survey.core x i) h.1 h.2⟩

end
end CoulombR12.LaunchCost
