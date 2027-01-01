import CoulombR12.LaunchCost.Capture
import CoulombR12.Seeds.Theorem

/-! One common book indexed only by the fixed grid and one large case. Each trajectory uses one seed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchCost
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
     {q₀ : Branch H}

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
variable  {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)}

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
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F}
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}
open Flight (Fails Light cost gap endpoint little Billed tolerance)
open Monitor (h₀)
open LaunchTest (fine coarse)
open Admission (Result Active Reaches domain)
open FirstEquality (power power_plus power_le fixed_label)
variable {i₀ j₀ : Fin n} {χ : ℝ} {E₁ : Set PhasePoint} {c c₁ : ℝ}
    {j₂ : Ed a₀.q} {m : ℕ}
attribute [local irreducible] Density.move

def sizes (m : ℕ) (_ : Full n) := Fintype.card (Option (Fin m))

def decodeIndex (m : ℕ) := (Fintype.equivFin (Option (Fin m))).symm

def Book (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε θ v η c c₁ : ℝ) (k b m : ℕ)
    (G : Seeds.Book w (sizes (n:=n) m)) :=
  ∀ j, Paid obs cal₀ d M ε θ v η c c₁ k b j.1.2 (decodeIndex m j.2) (G j)

variable {G : Seeds.Book w (sizes (n:=n) m)}
    (p : Book obs cal₀ d M ε θ v η c c₁ k b m G)

include p in
lemma Book.costs (p₀ : amount F w A k η c c₁ ≤ Seeds.choices K 0 n) :
    G.Costs obs cal₀ d M ε θ v k b (Seeds.choices K 0 n) := by
  intro j
  refine ⟨(p j).1,?_⟩
  intro t₀ l
  exact ((p j).2.1 t₀ l).trans (mul_le_mul_left p₀ _)

variable (fr : Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C θ η c c₁ k b m₁ r M₀ J₁ obs)
include fr

lemma book (m : ℕ) : ∃ G, Book obs cal₀ d M ε θ v η c c₁ k b m G := by
  choose G h using fun j : Specification.Cases w n (sizes m) =>
    paid fr j.1.2 (decodeIndex m j.2)
  exact ⟨G,h⟩

include p in
theorem admits (h : Trigger obs m x₁) :
    G.Admits obs cal₀ d M ε v η k b x₁ := by
  obtain ⟨i,t,I,e,bad,tr⟩ := h
  obtain ⟨D₀,g⟩ := grow fr tr
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => D₀,fun _ _ => some (),by simp,?_⟩
  rintro ⟨⟩
  refine ⟨⟨I,g⟩,fun H _ => ⟨(decodeIndex m).symm t,rfl,covers fr g tr bad ?_⟩⟩
  intro a₀
  have q := p ⟨⟨H,a₀⟩,(decodeIndex m).symm t⟩
  simpa only [Equiv.apply_symm_apply] using q

def budget (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η c c₁ : ℝ) (m : ℕ) :=
  (amount F w A k η c c₁).toReal + Fintype.card (Option (Fin m))

theorem suffices_test (m : ℕ) {E : Set (State n)}
    (h : ∀ y ∈ E, ∃ x : X₀, x.val = y ∧ Trigger obs m x) :
    Seeds.Suffices obs cal₀ d M ε θ v η k b 1 (budget F w A k η c c₁ m) 0 0 E := by
  obtain ⟨G,p⟩ := book fr m
  refine ⟨sizes m,G,?_,p.costs ?_,?_⟩
  · intro H
    simp only [one_pow,pow_zero,one_mul,mul_one,budget,sizes]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  · rw [Seeds.choices,pow_zero,mul_one,budget]
    exact le_trans (ENNReal.ofReal_toReal finite).symm.le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  intro y u
  obtain ⟨x,v,z⟩ := h y u
  exact ⟨x,v,admits p fr z⟩

end
end CoulombR12.LaunchCost
