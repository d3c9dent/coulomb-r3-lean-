import CoulombR12.LaunchCost.Book
import CoulombR12.LaunchCost.Prepare

/-! Both launch tests under the original iid sample law, including the very light range. -/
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

variable (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v)
    (tp : 0 < θ) (slack : ε < 9*θ)
include par u hw terms safe trees ranked cheap tp slack

theorem tested (m : ℕ) :
    Monitor.Charge F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁) β
      (launch F S₀ G₂ J₅) (fun obs => Trigger obs m) := by
  refine Seeds.charge_test u par safe terms.vp cheap tp slack ?_ ranked
  filter_upwards [prepare par u hw terms safe trees r] with M q
  filter_upwards [q] with C h
  obtain ⟨c,c₁,h⟩ := h
  refine ⟨1,budget F w A k η c c₁ m,0,0,zero_lt_one,by unfold budget; positivity,?_⟩
  filter_upwards [h] with n f X₀ obs _ panel growth
  exact suffices_test (f obs panel growth) m (by rintro _ ⟨x,h,rfl⟩; exact ⟨x,rfl,h⟩)

/-- Launch branch of the first stopping time, R12, subsection launch:occ. -/
theorem launch_occ :
    Monitor.Charge F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁) β
      (launch F S₀ G₂ J₅) Monitor.Observation.launch := by
  obtain ⟨m,_,g⟩ := Flight.grid
  obtain ⟨p,h,f⟩ := tested par u hw terms safe trees ranked cheap tp slack m
  have ext := Flight.external hw par.cp.cp par.dp par.dn.le (layers par) m₁
  have t := u.std
  refine ⟨_,h.add ext,?_⟩
  filter_upwards [f,t.term, Flight.exclude F S₀ (tiny t.reg terms.small) t.delta par.cp.cp
    par.dn.le d₁ m₁ A] with n c term q X₀ obs good
  have sub : Subtype.val '' {x | obs.launch x} ⊆
      Subtype.val '' {x | Trigger obs m x} ∪ {y | ¬Flight.Parent F S₀ c₀ d₁ D₁ m₁ n y} := by
    rintro _ ⟨x,k,rfl⟩
    by_cases y : Flight.Parent F S₀ c₀ d₁ D₁ m₁ n x.val
    · exact .inl ⟨x,trigger par.dn.le g
        (fun i => q (obs.first x) (obs.good x).start term y i ((good _ x.property).2.1 i)) k,rfl⟩
    exact .inr y
  exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add (c obs good) le_rfl))

end
end CoulombR12.LaunchCost
