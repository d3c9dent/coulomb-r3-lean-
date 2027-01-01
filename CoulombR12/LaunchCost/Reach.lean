import CoulombR12.LaunchCost.Volume

/-! At fixed relative pins, the tested phase must lie in the corresponding thin set. -/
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

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k (b+1) n J₁)
    (core : ∀ x : X₀, ∀ i, x.val i ∈ Initial.inner F S₀ n)
    (term : Graph.Terminal w D Z n) (delta : w.δ' ≤ w.p.deltaStar)
    (ok : MixedPins.room w cal₀ A n)
    (dv : v ≤ 0.00000000001)
    (control : CoulombR12.Comparison.Controls (F:=F) cal₀ w A n)
    (acc : ∀ x, Primitive.Accurate Primitive.full F w A (obs.paths x))
    (s : Unforced.Screen F S₀ w c₀ d₁ D₁ m₁ n C c E₁)
    (q : Rays.Ready F cal₀ w A Λ M C n) (u : Unforced.Beam F cal₀ w A M C n)

def Bound (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (χ : ℝ) (E₁ : Set PhasePoint) :=
  ∀ (x : X₀) (i : Fin n), middle obs i χ x →
    closedBall (x.val i) (Restoration.R Flight.precision n) ⊆ E₁

include dv in
lemma medium (p : Bound obs χ E₁) :
    Reaches obs cal₀ d M ε v k (b+1) J₁ a₀ false
      (domain obs d M ε η k (b+1) a₀ (middle obs a₀.ξ.val.val χ)) a₀.ξ.val (fun _ => E₁) := by
  intro x t h L g z _ _ _ _ _
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := obs.hn; omega)
  exact (closedBall_subset_closedBall (Interior.launch_radius nn dv)).trans (p x _ h.1)

include r₀ core term delta ok dv control acc s q u in
lemma large :
    Reaches obs cal₀ d M ε v k (b+1) J₁ a₀ false
      (domain obs d M ε η k (b+1) a₀ (heavy obs a₀)) a₀.ξ.val (cover F a₀ E₁) := by
  intro x t h L f z _ low data g eq
  obtain ⟨bad,j,p,l,hit⟩ := h.1
  have st := obs.first x
  have facts := control st (obs.good x).start delta term
  obtain ⟨clear,m⟩ := Unforced.measured st facts (acc x) r₀ data delta term ok
    low s q u hit l (core x _) bad
  rw [eq j p clear] at m
  exact ((closedBall_subset_closedBall (Interior.launch_radius r₀.limit.n₁ dv)).trans m).trans
    (subset_iUnion₂_of_subset j p Subset.rfl)

end
end CoulombR12.LaunchCost
