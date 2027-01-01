import CoulombR12.IntervalEvent.Duo
import CoulombR12.IntervalEvent.Angles

/-! Summable families of tests on one fixed route. A single measurable function pays for every admissible choice. -/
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

/- The set is common to the whole event. Its members may have different
anchors and different allocations. No sample-dependent choice is integrated. -/
def Issued (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (M ε Z₀ v C θ η : ℝ) (k b : ℕ) (c₂ : ℝ≥0∞) (U₀ : Set (Test a₀)) :=
  ∃ f : State n → ℝ≥0∞, Measurable f ∧
    (∫⁻ y, f y ∂Volume.iid F.base (Fin n)) ≤ offer F w A ε Z₀ v C θ k (b+1)
      (lim w.g k η) c₂ ⟨H,a₀⟩ ∧
    ∀ᵐ y ∂Volume.iid F.base (Fin n), ∀ u ∈ U₀, u.Pays obs M ε v k (lim w.g k η) y (f y)

lemma mono {Y Y' : ℝ≥0∞} (h : u.Pays obs M ε v k J₀ x₂ Y) (l : Y ≤ Y') :
    u.Pays obs M ε v k J₀ x₂ Y' := by
  intro x eq size c J T B co m s t
  exact (h x eq size c J T B co m s t).trans l

include panel in
theorem issue (valid : u.Valid obs cal₀ d M ε k (b+1))
    (cost : u.Costs (F:=F) cal₀ A θ v c₂) :
    Issued obs M ε Z v C θ η k b c₂ {u} := by
  obtain ⟨f,m,e,h⟩ := Seeds.route panel.survey panel.opt panel.room valid cost (lim w.g k η)
  refine ⟨f,m,e,?_⟩
  filter_upwards [h] with y p z eq
  rwa [Set.mem_singleton_iff.mp eq]

lemma offer_le (l : Y ≤ W₂) :
    offer F w A ε Z v C θ k b J₀ Y ⟨H,a₀⟩ ≤ offer F w A ε Z v C θ k b J₀ W₂ ⟨H,a₀⟩ := by
  unfold offer
  split
  · exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_left l _) _) _
  exact le_rfl

theorem Issued.more (p : Issued obs M ε Z v C θ η k b Y U₀) (l : Y ≤ W₂) :
    Issued obs M ε Z v C θ η k b W₂ U₀ := by
  obtain ⟨f,m,e,t⟩ := p
  exact ⟨f,m,e.trans (offer_le l),t⟩

theorem sum [Fintype ι] {R : ι → Set (Test a₀)} {L : ι → ℝ≥0∞}
    (p : ∀ i, Issued obs M ε Z v C θ η k b (L i) (R i))
    (l : ∑ i, L i ≤ c₂) : Issued obs M ε Z v C θ η k b c₂ (⋃ i, R i) := by
  choose f m e h using p
  refine ⟨fun y => ∑ i, f i y,Finset.measurable_sum _ (fun _ _ => m _),?_,?_⟩
  · rw [lintegral_finsetSum _ (fun _ _ => m _)]
    refine (Finset.sum_le_sum fun i _ => e i).trans (le_trans ?_ (offer_le l))
    simp only [offer]
    split
    · simp only [Finset.mul_sum,Finset.sum_mul,le_refl]
    simp
  filter_upwards [ae_all_iff.mpr h] with y hy u s
  obtain ⟨i,mi⟩ := mem_iUnion.mp s
  exact mono (hy i u mi) (Finset.single_le_sum (f:=fun j => f j y) (fun _ _ => bot_le) (Finset.mem_univ i))

end
end CoulombR12.Allocation
