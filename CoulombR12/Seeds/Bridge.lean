import CoulombR12.Seeds.Markov

/-! A sharp bridge bound with a single arbitrarily small allowance across the whole route. -/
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

/-- The bridge surcharge has exponent exactly 12v up to an arbitrarily small total loss. -/
theorem bridge (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (v : ℝ) (xp : 0 < X₃) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Full n} (a₀ : Specification.Route w H),
      Volume.bridgeCost w B A n v ^ bridges a₀.q ≤ power n (12*v*bridges a₀.q + X₃) := by
  let K := TreeVolume.bridgeFee B.T A.Tbar (TreeVolume.spanR B w.β) A.A
  let x := X₃/(2*(w.g:ℝ)+1)
  have p : 0 < x := by unfold x; positivity
  have h := PinMoment.log_budget (by linarith : 12*v < 12*v+x) (abs_nonneg K) 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with n q u
  intro H a₀
  have l : Volume.bridgeCost w B A n v ≤ power n (12*v+x) := ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _))
      (power_nn _ _)).trans q)
  refine (pow_le_pow_left' l _).trans ?_
  rw [←power_times,add_mul]
  refine power_le (by exact_mod_cast u) (add_le_add le_rfl ?_)
  have t : (bridges a₀.q:ℝ) ≤ 2*w.g := by exact_mod_cast a₀.bridges
  exact (mul_le_mul_of_nonneg_left (t.trans (le_add_of_nonneg_right zero_le_one)) p.le).trans_eq
    (div_mul_cancel₀ X₃ (by positivity))
  
lemma initial (a₀ : Specification.Route w H) :
    Volume.cap F.base ^ Fintype.card H.verts * Volume.price w F.base Z k b ≤
    (Volume.cap F.base * (1+Volume.price w F.base Z k b)) ^ Fintype.card H.verts := by
  rw [mul_pow]
  exact mul_le_mul_right ((le_add_self).trans (le_self_pow₀ le_self_add a₀.order_pos.ne')) _

lemma edge_cost (a₀ : Specification.Route w H) :
    (40:ℝ≥0∞)^H.edgeSet.ncard ≤ ((40:ℝ≥0∞)^(w.g+1))^Fintype.card H.verts := by
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) a₀.sparsity

end
end CoulombR12.Seeds
