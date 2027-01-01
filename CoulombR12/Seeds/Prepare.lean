import CoulombR12.Seeds.Theorem
import CoulombR12.Budget.Early

/-! Choose the graph selection cutoff for enlargements independently of the depth of the local tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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

open FirstEquality (power power_le power_one power_times power_plus power_zero power_nn size_tree)
open CoulombR12.Tree (d₀)
open Budget (unit unit_fin unit_real)
open Specification (Cases entryFee encode route_sum)
variable {X₃ K₁ C₂ : ℝ} {J₀ : ℕ} {sizes : Full n → ℕ} {c₂ : ℝ≥0∞} 
    {G : Book w sizes}
open Budget (launch Base Early Late)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {E₂ : ∀ n, State n → Prop}
    {test : ∀ {n : ℕ} {X₀ : Set (State n)},
      Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀ → X₀ → Prop}

/-- The stopping and selection hypotheses with the enlarged size cutoff. -/
structure Inputs (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d ε D Z β v η : ℝ) (k b : ℕ) : Prop where
  std : Base F w cal₀ A Λ d ε D Z β v k
  prep : Budget.Ready F w cal₀ A Λ d ε D Z v k (b+1)
  eta : η ≤ w.p.nu
  room : Room w A
  growth : ∀ᶠ n in atTop, Growth w D Z β η k n
  select : ∀ᶠ n in atTop, Extraction.Selects w ε d D Z (lim w.g k η) n
  levels : ∀ᶠ n in atTop, Extraction.Levels w ε D Z (lim w.g k η) n

variable (u : Inputs F w cal₀ A Λ d ε D Z β v η k b)
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₂)

include u par in
theorem survey (J : ℕ → Set PhasePoint) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {X₀ : Set (State n)}
      (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
      (∀ y ∈ X₀, launch F S₀ G₂ J n y) →
      Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ (lim w.g k η) m₁ M₀ (J n) obs := by
  have l := u.std.reg
  have sl := u.std.slots
  obtain ⟨_,_,_,_,t⟩ := Dates.stopped F A u.std.len l.bar w u.std.delta u.std.supply l.tol
    l.narrow l.fine l.gamma sl.support sl.member sl.sizes.1 sl.less D Z
  filter_upwards [t] with M t
  filter_upwards [t,u.std.term,u.select,u.levels,Dates.changes cal₀ A w.p
    (by linarith [l.fine,A.pp]) sl.less.le] with n q term h lev c X₀ obs good
  refine ⟨?_,fun x => (good _ x.2).2.1,fun x => (good _ x.2).2.2,
    fun x => par.fan n _ (good _ x.2).1⟩
  intro x
  obtain ⟨_,s,a⟩ := q term (obs.first x) (obs.good x).start
  exact ⟨s,Dates.both s (by rw [s.size];exact c) sl a h lev⟩

include u par in
theorem panels (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n)) (r₀ : Ranks.Enough r) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {X₀ : Set (State n)}
      (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
      (∀ y ∈ X₀, launch F S₀ G₂ J₅ n y) →
      Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v 1 C 1 η k b m₁ r M₀ (J₅ n) obs := by
  filter_upwards [eventually_ge_atTop 1,survey u par J₅] with M m e
  filter_upwards [Budget.options u.std par u.prep safe r₀ m] with C h
  filter_upwards [h 1 zero_le_one 1 le_rfl,e,u.std.trees] with n opt g t X₀ obs j
  exact ⟨opt,g obs j,u.std.tests,t,u.eta,u.std.du,u.room⟩

end
end CoulombR12.Seeds
