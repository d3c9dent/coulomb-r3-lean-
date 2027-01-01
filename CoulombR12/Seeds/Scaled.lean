import CoulombR12.Seeds.Disintegrate

/-! The retained lower bound pays the clipped specification once, before any time projection. -/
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

open Passages.Graph (sums)
open Chords (clock headCost loss)
open FirstEquality (power power_plus power_le power_zero power_one power_times)
open Specification (omittedIntegral probabilities stitch)
variable {u : ℝ} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {J₀ : H.coe.Subgraph} {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {U₀ : Set (Times a₀.q)} {e₁ : Sym2 (Fin n)}
    (sch : Dates.Schedule cal A w.p d M P)
    (c : Compatible w B A β k hn hc a₀)
    (zeta : A.ζ = w.ζ)

def useTimes (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (d M Z : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (H : Full n) (J : Pins.Request n) :=
  Dates.admitted B A w (labels hn hc) H k b d M Z J hn

include sch in
theorem Grown.scaled (p : Grown w B A β η k (labels hn hc) I₀ D₀)
    (good : Dates.GoodTimes B A w (labels hn hc) hn D₀ (slope w B A (labels hn hc) D₀)
      (Extraction.specified w n) d M ε D Z ((n:ℝ)^(-ε) *
      Extraction.massOf B A P.t₁ (labels hn hc) D₀))
    (T : Full n → Pins.Request n)
    (v : ∀ H ∈ pool w B A ε D Z hn (labels hn hc) D₀,
      Dates.Valid B A w (labels hn hc) H b (T H)) (B₀ : ℝ≥0∞) :
    min B₀ 1 ≤ ∑ H ∈ pool w B A ε D Z hn (labels hn hc) D₀,
      contribution w B A ε M hn hc D₀ H (T H)
        (useTimes w B A d M Z k b hn hc H (T H)) B₀ := by
  let f := labels hn hc
  let J := pool w B A ε D Z hn f D₀
  let C := Extraction.massOf B A P.t₁ f D₀
  let W := fun H => Pins.timeProduct (Dates.draws B A w f M (T H)) H
  let E := fun H => useTimes w B A d M Z k b hn hc H (T H)
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ps := Real.rpow_pos_of_pos pn ε
  have pc : 0 < C := lt_of_lt_of_le (by positivity : (0:ℝ) < (n:ℝ)^(-2:ℝ)) p.heavy
  have l : (n:ℝ)^(-ε)*C/2 ≤ ∑ H ∈ J, Pins.retainedCost (flags B A.ψ f)
      (slope w B A f D₀) ((n:ℝ)^A.ζ) (sums B A f P.t₁) H * (W H).real (E H) :=
    (good.2 k b T v).2
  have y : 1 ≤ 2*(n:ℝ)^ε * ∑ H ∈ J, bill w B A f D₀ H * (W H).real (E H) := by
    unfold bill
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l pc.le) (by positivity))
    rw [Real.rpow_neg pn.le]
    change 1 ≤ 2*(n:ℝ)^ε * (((n:ℝ)^ε)⁻¹ * C / 2 / C)
    field_simp
    norm_num
  have j := ENNReal.ofReal_le_ofReal y
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg (bill_nn sch) measureReal_nonneg),Finset.mul_sum] at j
  refine (show min B₀ 1 ≤ _ from le_trans (one_mul _).symm.le (mul_le_mul_left j _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [ENNReal.ofReal_mul (bill_nn sch),measureReal_def,contribution,mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right ENNReal.ofReal_toReal_le _) _) _

end
end CoulombR12.Seeds
