import CoulombR12.Seeds.Bridge

/-! The vertex factor pays for labelling. The remaining power displays the two bridge counts. -/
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

def front (a₀ : Specification.Route w H) (θ v X : ℝ) :=
  1 + X + ((w.α+w.ζ)*extra a₀) + (12*v*bridges a₀.q + X) +
    (-1-10*θ-12*v*(Specification.insideCost a₀.q a₀.J:ℝ))

theorem front_cost (a₀ : Specification.Route w H) (np : 0 < (n:ℝ))
    (h : Volume.bridgeCost w F.base A n v ^ bridges a₀.q ≤ power n (12*v*bridges a₀.q+X₃))
    (l : (Selection.levels n:ℝ≥0∞)^(2*w.g) ≤ power n X₃) :
    (Selection.count w a₀.q:ℝ≥0∞) * head w a₀ * Ranks.total F w A Z v C k b a₀.q *
      target θ v a₀ ≤
    (Budget.unit F w A Z C k b * ENNReal.ofReal (n:ℝ)⁻¹)^Fintype.card H.verts *
      power n (front a₀ θ v X₃) := by
  have t := (size_tree a₀.tree).1
  rw [←Set.fintypeCard_eq_ncard] at t
  have s : (8:ℝ≥0∞)^Fintype.card (Ed a₀.q) ≤ (8:ℝ≥0∞)^Fintype.card H.verts :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Selection.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    head,Ranks.total,Restriction.factor,TreeVolume.expense,t]
  refine (mul_le_mul_left (mul_le_mul' (mul_le_mul' (mul_le_mul' s l)
    (mul_le_mul' (edge_cost a₀) le_rfl))
    (mul_le_mul' (mul_le_mul' (initial a₀) (mul_le_mul' le_rfl h)) le_rfl)) _).trans ?_
  rw [FirstEquality.spend_one np _ _ t,front,power_plus np (1+X₃+_+_),
    power_plus np (1+X₃+_),power_plus np (1+X₃),power_plus np 1]
  unfold Budget.unit target power
  simp only [mul_pow]
  exact le_of_eq (by ring)

end
end CoulombR12.Seeds
