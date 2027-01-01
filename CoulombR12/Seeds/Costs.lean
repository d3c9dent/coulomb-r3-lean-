import CoulombR12.Seeds.Tests

/-! Count only the lost stamps and keep the fixed-size exterior gain separate. -/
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
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
variable {u : Test a₀} {h₂ : Config (Ed a₀.q) → ℝ≥0∞}
    {x₂' : State n} {μ₁ : Sym2 (Fin n) → Measure ℝ}
open FirstEquality (Known forget)
open MixedPins (graph)
open Selection (Subtree edges_inj levels count Scale get shell)
open Restriction (Prepared Plan Majorant)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (pay : Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ G₀ m₁ M₀ J₁ obs)
    {acc : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁}
variable {v₁ : Times a₀.q}
    (hit : event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁ P v₁)
    (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (loc : Placed B₁ a₀.q a₀.origin)
open Stamped (taxes)
open Unmarked (back)
open TreeVolume (internal_iff)
open Measured (times)
variable (room : Room w A) (a₁ : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁)
    (off : ∀ j ∉ internal a₀, ¬tagged a₀.F a₀.q j)
    (m₀ : s(x,y) ∈ chords a₀.q) (no : s(x,y) ∉ a₀.J.edgeSet)
open FirstEquality (power power_le power_times power_zero power_plus power_one)
open Ranks (total top)
open Stamped (ordinaryCost stampedCost)
open Volume (laws ceiling payment)
open CoulombR12.Tree (d₀)
open Initial (ud)
open Restriction (factor)
variable {J₀ : ℕ} {c₂ : ℝ≥0∞}

def saving (a₀ : Specification.Route w H) : ℝ := if extra a₀ = 0 then 0 else d₀

lemma ordinaryCost_le (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ)
    (q : Branch H) (U : Set (Sym2 (Fin n))) (S : Finset (Ed q)) :
    ordinaryCost w F.base A q U S ≤
      top F w A C ^ (Fintype.card (Ed q)+1) * Measured.saving n ^ taxes q U S := by
  have e : ENNReal.ofReal (ceiling w F.base A) ≤ top F w A C :=
    (le_max_left ..).trans (le_max_right ..)
  rw [ordinaryCost,mul_comm]
  exact mul_le_mul_left ((pow_le_pow_left' e _).trans (pow_le_pow_right' (Ranks.top_one ..)
    (Nat.le_succ _))) _

lemma ordinary_le (nn : 1 ≤ (n:ℝ)) (q : Branch H)
    (U : Set (Sym2 (Fin n))) (S : Finset (Ed q)) :
    ordinaryCost w F.base A q U S ≤ top F w A C ^ (Fintype.card (Ed q)+1) :=
  (ordinaryCost_le F w A C q U S).trans (mul_le_of_le_one_right' (Ranks.price_one nn _))

lemma saved (nn : 1 ≤ (n:ℝ)) (h : extra a₀ = 0 ∨ 0 < taxes a₀.q a₀.F S) :
    ordinaryCost w F.base A a₀.q a₀.F S ≤ top F w A C ^ (Fintype.card (Ed a₀.q)+1) *
      power n (-saving a₀) := by
  refine (ordinaryCost_le F w A C _ _ _).trans (mul_le_mul_right ?_ _)
  by_cases eq : extra a₀ = 0
  · rw [saving,ite_eq_left eq,neg_zero,power_zero]
    exact Ranks.price_one nn _
  rw [saving,ite_eq_right eq]
  have e : -ud * (taxes a₀.q a₀.F S:ℝ) ≤ -d₀ := by
    rw [neg_mul,neg_le_neg_iff]
    exact Tree.short_le.trans (le_mul_of_one_le_right Initial.ud_pos.le
      (by exact_mod_cast h.resolve_left eq))
  have z := power_le nn e
  rw [power_times] at z
  exact z

lemma size (m : (graphOf a₀).edgeSet.ncard ≤ J₀) : (internal a₀).card ≤ J₀ := by
  rw [← Finset.card_image_of_injective (internal a₀) (TreeVolume.label_injective a₀.q)]
  apply le_trans _ m
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  intro e p
  obtain ⟨j,q,rfl⟩ := Finset.mem_image.mp p
  exact (Finset.mem_filter.mp q).2

lemma loss_le (n₃ : 3 ≤ (n:ℝ)) (m : (graphOf a₀).edgeSet.ncard ≤ J₀) :
    (blockCount n:ℝ≥0∞) ^ Stamped.losses a₀.q a₀.F (internal a₀) S ≤ power n (J₀+3*w.g:ℕ) := by
  have q : blockCount n ≤ n := Nat.ceil_le.mpr
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < (n:ℝ))).trans (by linarith))
  have s : Stamped.losses a₀.q a₀.F (internal a₀) S ≤ J₀+3*w.g := by
    unfold Stamped.losses
    have := tax_le S
    have := size m
    have := a₀.bridges
    omega
  rw [power,Real.rpow_natCast,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  exact (pow_le_pow_left' (Nat.cast_le.mpr q) _).trans
    (pow_le_pow_right' (by exact_mod_cast (show 1 ≤ n from (one_le_blockCount n₃).trans q)) s)

end
end CoulombR12.Seeds
