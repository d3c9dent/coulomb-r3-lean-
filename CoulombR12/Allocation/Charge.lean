import CoulombR12.Allocation.Basis

/-! A decaying bound for events covered by the refined seed sum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Allocation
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

open Seeds (Panel offer Inputs affordable choices)
open Specification (Cases)
variable {sizes : Full n → ℕ} {c₂ : ℝ≥0∞}
  {U₀ : Set (Test a₀)} {u : Test a₀} {ι : Type}
  (panel : Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C₀ C L₀ η k b m₁ r M₀ J₁ obs)

open Budget (launch Base Early Late)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {E₂ : ∀ n, State n → Prop}
    {test : ∀ {n : ℕ} {X₀ : Set (State n)},
      Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀ → X₀ → Prop}

variable (data : Inputs F w cal₀ A Λ d ε D Z β v η k b)
    (par : Integrals.Parameters F S₀ w A c₀ d₁ D₁ m₁ M₀ G₂)

include data par in
theorem charge_test (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (vp : 0 < v) (bill : affordable w v) (tp : 0 < θ) (slack : ε < 9*θ)
    (use : ∀ᶠ M : ℝ in atTop, ∀ᶠ C : ℝ in atTop,
      ∃ (C₂ K : ℝ) (l₁ l₂ : ℕ), 0 < C₂ ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ {X₀ : Set (State n)}
        (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀),
        (∀ y ∈ X₀, launch F S₀ G₂ J₅ n y) →
        Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v 1 C 1 η k b m₁ r M₀ (J₅ n) obs →
        Seeds.Growth w D Z β η k n →
        Suffices obs cal₀ d M ε θ v η C k b C₂ K l₁ l₂ (Subtype.val '' {x | test obs x}))
    (r₀ : Ranks.Enough r) :
    Monitor.Charge F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁) β
      (launch F S₀ G₂ J₅) test := by
  obtain ⟨M,t,p⟩ := (use.and (Seeds.panels data par safe r₀)).exists
  obtain ⟨C,⟨C₂,K,l₁,l₂,cp,kp,h⟩,e⟩ := (t.and p).exists
  obtain ⟨J,j,z⟩ := seed F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ 1 C 1 η k b m₁ r M₀
    vp bill tp cp kp l₁ l₂
  refine ⟨fun n => ENNReal.ofReal (J * (n:ℝ)^(-9*θ+ε)),
    ⟨J,9*θ-ε,j.le,sub_pos.mpr slack,Eventually.of_forall (fun _ => ?_)⟩,?_⟩
  · dsimp;rw [show -9*θ+ε = -(9*θ-ε) by ring]
  filter_upwards [z,e,h,data.growth] with n q t s g X₀ obs good
  exact q obs (t obs good) _ (s obs good (t obs good) g)


end
end CoulombR12.Allocation
