import CoulombR12.Seeds.Sum
import CoulombR12.Seeds.Powers

/-! The complete count gives the exponent minus nine theta plus epsilon. -/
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

theorem offered_sum (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z C ε : ℝ) (k b J₀ : ℕ) (vp : 0 < v) (bill : affordable w v)
    (tp : 0 < θ) (cp : 0 < C₂) (kp : 0 ≤ K) (l₁ l₂ : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, ∀ sizes : Full n → ℕ,
      (∀ H, (sizes H:ℝ) ≤ C₂ ^ Fintype.card H.verts * (K * Real.log n ^ l₁)) →
      (∑ j : Cases w n sizes, offer F w A ε Z v C θ k b J₀ (choices K l₂ n) j.1) ≤
        ENNReal.ofReal (J * (n:ℝ)^(-9*θ+ε)) := by
  have xp : 0 < θ/5 := by positivity
  obtain ⟨J,j,t⟩ := sum F w A Z C θ k b J₀ vp bill cp xp
  refine ⟨2*J,by positivity,?_⟩
  filter_upwards [t,logarithm xp kp l₁,logarithm xp kp l₂,eventually_gt_atTop 0] with n q y z p
  intro sizes m
  have g (H) : (sizes H:ℝ≥0∞) ≤ ENNReal.ofReal C₂ ^ Fintype.card H.verts * choices K l₁ n := by
    have e := ENNReal.ofReal_le_ofReal (m H)
    rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (pow_nonneg cp.le _),
      ENNReal.ofReal_pow cp.le] at e
    exact e
  exact (offered g).trans ((mul_le_mul' (mul_le_mul' (mul_le_mul_right y _) z)
    q).trans_eq (add_powers (Nat.cast_pos.mpr p) j))

end
end CoulombR12.Seeds
