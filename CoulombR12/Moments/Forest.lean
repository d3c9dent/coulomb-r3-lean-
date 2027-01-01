import CoulombR12.Moments.Pairs

/-! Lemma l:pinmoments (a). In the two copies, only membership of this forest edge in the angular matching must agree. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)

open CoulombR3.Section3.PinMoment (left right label_sum touching)
include w w'

theorem adjacent_both
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0) (j : Sym2 (Fin n))
    {x : ℝ} (a : Allowed B u r l d M (labels hn hc j) x) (b : Allowed B u r l d M (labels hn hc' j) x)
    (h : matched B u (Scales.params r l) (labels hn hc j)) (h' : matched B u (Scales.params r l) (labels hn hc' j)) :
    let W := PinMoment.window (Scales.params r l) n (min P.t₁ Q.t₁) (pin x)
    ∑ i ∈ touching j, charge (labels hn hc i) (labels hn hc' i) W ≤ 4*(n:ℝ)^(-10*(Scales.params r l).chi) := by
  intro W
  have c : Copies P Q := ⟨w.data.setup.h0,w'.data.setup.h0,w.data.size,w'.data.size⟩
  have mw : MeasurableSet W := window_meas .. 
  have sub : W ⊆ common P Q := inter_subset_left
  have x₁ := (label_sum hn hc j (fun e => amount e W) (fun _ =>
    setIntegral_nonneg mw fun _ ht => cubic_nonneg w.data.setup.h0 (left (sub ht)))).trans
    (w.adjacent a h (min_le_left _ Q.t₁))
  have x₂ := (label_sum hn hc' j (fun e => amount e W) (fun _ =>
    setIntegral_nonneg mw fun _ ht => cubic_nonneg w'.data.setup.h0 (right (sub ht)))).trans
    (w'.adjacent b h' (min_le_right P.t₁ _))
  refine le_trans (Finset.sum_le_sum fun i _ => c.charge_le (labels hn hc i) (labels hn hc' i)
    mw sub) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith

theorem forest (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    (j : Sym2 (Fin n))
    (a : Allowed B u r l d M (labels hn hc j) x) (b : Allowed B u r l d M (labels hn hc' j) x)
    (same : matched B u (Scales.params r l) (labels hn hc j) ↔ matched B u (Scales.params r l) (labels hn hc' j)) :
    let e := labels hn hc j
    let f := labels hn hc' j
    let W := PinMoment.window (Scales.params r l) n (min P.t₁ Q.t₁) (pin x)
    (¬matched B u (Scales.params r l) e → both e f (common P Q) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).chi/2)) ∧
    (matched B u (Scales.params r l) e → both e f (common P Q) (pin x) ≤ 4*constant cal M ∧
      both e f (common P Q \ W) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).nu) ∧
      ∑ i ∈ touching j, charge (labels hn hc i) (labels hn hc' i) W ≤ 4*(n:ℝ)^(-10*(Scales.params r l).chi)) := by
  intro e f W
  refine ⟨fun h => pair_off w w' a b h (mt same.mpr h),fun h => ?_⟩
  have q := pair_on w w' a b h (same.mp h)
  exact ⟨q.1,q.2,adjacent_both w w' hn hc hc' j a b h (same.mp h)⟩

end
end CoulombR12.Moments
