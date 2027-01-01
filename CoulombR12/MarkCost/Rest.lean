import CoulombR12.MarkCost.Build

/-! Tree inverses remaining after the last mark, including the alternate edge at a high threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkCost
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
variable {j₂ : Ed a₀.q} {δ χ τ : ℝ}
    (mark : j₂ ∈ marks a₀)
    (price : FullMark.Prices F w cal₀ A M C₀ v τ n J₁)
attribute [local irreducible] Density.move

open Flight (adjusted adjusted_pos)
open VelocityTest (keptSet)
variable {e e₂ : Sym2 (Fin n)} (h : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (co : Compatible w F.base A β k hn hc a₀) (cut : a₀.cut = none)
    (caps : 4*w.α < min A.κ (10*A.a))
    (debt : Reduction.loss n (adjusted F A (labels hn hc)) (graphOf a₀) ≤ δ)

include h co

lemma rest_eq (j : Ed a₀.q) :
    rest F.base A a₀ j hn hc = ENNReal.ofReal
      (∏ i ∈ (keptSet a₀).erase (label a₀.q j), (adjusted F A (labels hn hc) i)⁻¹) := by
  rw [keptSet,←Chords.inside_image,←Finset.image_erase (TreeVolume.label_injective _),
    Finset.prod_image (TreeVolume.label_injective _).injOn,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (adjusted_pos h _).le)]
  unfold rest Restriction.corrected
  apply Finset.prod_congr rfl
  intro i _
  rw [adjusted,co.dist _ (mem_label a₀.span i)]
  by_cases d : label a₀.q i ∈ a₀.F
  · rw [ite_eq_left d,ite_eq_left (show tagged a₀.F a₀.q i from d)]
    rfl
  rw [ite_eq_right d,ite_eq_right (show ¬tagged a₀.F a₀.q i from d)]
  rfl

include debt in
lemma rest_le (j : Ed a₀.q) :
    rest F.base A a₀ j hn hc ≤ power n δ := by
  rw [rest_eq h co]
  apply ENNReal.ofReal_le_ofReal
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  simpa only [sub_zero] using VelocityTest.sub_product (x:=0) (G₀:=graphOf a₀) nn
    (adjusted_pos h) (Finset.empty_subset ((keptSet a₀).erase (label a₀.q j)))
    ((Finset.erase_subset ..).trans Finset.inter_subset_right) (by simp) debt

include debt caps cut mark in
theorem rest_heavy (big : w.ζ < χ) (m : e ∈ (graphOf a₀).edgeSet)
    (off : ¬Marks.marked F.base A.ψ (labels hn hc e))
    (v : (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) P.t₁ e) :
    rest F.base A a₀ j₂ hn hc ≤ power n (δ-χ) := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ne : e ≠ label a₀.q j₂ := by
    rintro rfl
    exact off ((co.dist _ (mem_label a₀.span j₂)).mpr (Finset.mem_filter.mp mark).2)
  obtain ⟨f,b,q,d⟩ := Flight.alternate h co cut big m ne v
  have l : -(4*w.α) ≤ χ := by linarith [w.ha,w.hz,w.p.hlam_pos]
  have a := (Real.rpow_le_rpow_of_exponent_le nn.le l).trans q
  rw [rest_eq h co]
  apply ENNReal.ofReal_le_ofReal
  exact VelocityTest.sub_product nn (adjusted_pos h)
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨d,b⟩))
    ((Finset.erase_subset ..).trans Finset.inter_subset_right)
    (by rw [Finset.prod_singleton,Flight.no_gain h caps f a]; exact q) debt

end
end CoulombR12.MarkCost
