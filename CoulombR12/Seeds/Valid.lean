import CoulombR12.Seeds.Margin

/-! Verification of the precise hypotheses of the count over all labelled routes. -/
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

def charge (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C θ : ℝ) (k b J₀ : ℕ) (C₂ : ℝ) (t : Routes w n) :=
  if Fintype.card t.1.verts ≤ 101*blockCount n then
    ENNReal.ofReal C₂ ^ Fintype.card t.1.verts *
      ((Selection.count w t.2.q:ℝ≥0∞) * head w t.2 * Ranks.total F w A Z v C k b t.2.q *
        target θ v t.2) *
      min (power n (-saving t.2/2)) (block w Z k b (J₀+1) t.2.q)
  else 0

def base (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z C : ℝ) (k b : ℕ) (C₂ : ℝ) := ENNReal.ofReal C₂ * Budget.unit F w A Z C k b

lemma base_fin : base F w A Z C k b C₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top unit_fin

lemma base_pos (cp : 0 < C₂) : 0 < (base F w A Z C k b C₂).toReal :=
  ENNReal.toReal_pos (mul_ne_zero (ENNReal.ofReal_pos.mpr cp).ne' Budget.unit_pos.ne') base_fin

theorem valid_cost (nn : 1 ≤ (n:ℝ)) (vp : 0 < v) (bill : affordable w v)
    (h : ∀ {H : Full n} (a₀ : Specification.Route w H),
      Volume.bridgeCost w F.base A n v ^ bridges a₀.q ≤ power n (12*v*bridges a₀.q+X₃))
    (l : (Selection.levels n:ℝ≥0∞)^(2*w.g) ≤ power n X₃) :
    Specification.ValidCost (base F w A Z C k b C₂).toReal (-10*θ+2*X₃)
      (-10*θ+2*X₃+d₀+(J₀+1+3*w.g:ℕ)) (Budget.cap w Z k b) (blockCount n)
      (charge (n:=n) F w A Z v C θ k b J₀ C₂) := by
  rintro ⟨H,a₀⟩
  have np := zero_lt_one.trans_le nn
  unfold charge
  split
  next q =>
    rw [entryFee,ite_eq_left (show Fintype.card (encode ⟨H,a₀⟩).1 ≤ 101*blockCount n from q)]
    refine (mul_le_mul_left (mul_le_mul_right (front_cost a₀ np (h a₀) l) _) _).trans ?_
    rw [←mul_assoc,←mul_pow,←mul_assoc (ENNReal.ofReal C₂),block,show ENNReal.ofReal C₂ * Budget.unit F w A Z C k b = base F w A Z C k b C₂ from rfl,
      Budget.normalize np _ _ _ _ _ (base F w A Z C k b C₂) base_fin]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_min
      (Real.rpow_le_rpow_of_exponent_le nn (margin a₀ vp bill))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le nn
        (add_le_add_left (large_margin a₀ vp bill) _)) ?_)) (by positivity))
    exact Counting.prob_nonneg _ _ _
  exact bot_le

end
end CoulombR12.Seeds
