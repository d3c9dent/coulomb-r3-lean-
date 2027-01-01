import CoulombR12.Admission.Trial
import CoulombR3.Section3.SeedTickets

/-! Borel terminality for growth with the modified physical and marked masses. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Admission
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
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}

open FirstEquality (fixed_label)
open CoulombR12.Passages.Graph (sums)
variable (len : a = A.Tbar)

/-- Only terminality of the designated graph is tested here. The growth
history is used at capture, where one actually knows the original seed. -/
def terminal (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (β η : ℝ) (k : ℕ) (f : Sym2 (Fin n) → LocalEdge P) (D₀ : Full n) :=
  D₀.Connected ∧ D₀.edgeSet.ncard ≤ lim w.g k η ∧
  ∀ I, ¬Reduction.Move n η w.α β (sums B A f P.t₁) w.g k D₀ I

include len in
lemma move (D I : Full n) (η b₀ : ℝ) (k : ℕ) :
    Known fun x => Reduction.Move n η w.α b₀
      (sums F.base A (labels obs.hn (obs.hc x)) (obs.paths x).t₁) w.g k D I := by
  have s := Draws.book obs len
  let f (x : X₀) := sums F.base A (labels obs.hn (obs.hc x)) (obs.paths x).t₁
  have m : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, Measurable fun x => f x e :=
    fun e he => s.total (fixed_label obs.hn obs.hc (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ he))
  let E := Reduction.edges I \ Reduction.edges D
  have b (e) (he : e ∈ E) := m e (I.edgeSet_subset
    ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp he).1))
  unfold Reduction.Move
  refine Known.either (Known.take fun u _ => Known.some fun v => ?_) ?_
  · by_cases h : (⊤ : SimpleGraph (Fin n)).Adj u v
    · refine ((Known.const (s(u,v) ∉ D.edgeSet)).both ((Known.lt
          (measurable_const (a:=(n:ℝ)^η)) (m s(u,v) h)).both
            (Known.const (I = D ⊔ (⊤ : SimpleGraph (Fin n)).subgraphOfAdj h)))).congr fun _ => ?_
      exact ⟨fun a => ⟨h,a⟩,fun ⟨_,a⟩ => a⟩
    simp only [h,IsEmpty.exists_iff]
    exact Known.const _
  refine (Known.const _).both ((Known.const _).both ((Known.const _).both
    ((Known.const _).both (Known.both ?_ ?_))))
  · refine Known.each ?_
    intro e he
    exact Known.le measurable_const (b e (by simpa only [E,Finset.mem_sdiff] using he))
  let P₀ (y : X₀) e := e ∈ E ∧ f y e < (n:ℝ)^b₀
  apply Known.bits P₀
  · intro e
    by_cases h : e ∈ E
    · exact (Known.const _).both (Known.lt (b e h) measurable_const)
    simp only [P₀,h,false_and]; exact Known.const _
  intro x y t u
  have eq : E.filter (fun e => f x e < (n:ℝ)^b₀) = E.filter (fun e => f y e < (n:ℝ)^b₀) := by
    ext e; rw [Finset.mem_filter,Finset.mem_filter]; exact t e
  convert (congrArg Finset.card eq).symm.le.trans
    (show (E.filter (fun e => f x e < (n:ℝ)^b₀)).card ≤ 100*(w.g+1)^2 from by
      convert u using 2; congr 1; ext e; simp only [E,Finset.mem_sdiff]) using 2
  congr 1; ext e; simp only [E,Finset.mem_sdiff]

include len in
lemma terminal_known (D₀ : Full n) (η : ℝ) (k : ℕ) :
    Known fun x => terminal w F.base A β η k (labels obs.hn (obs.hc x)) D₀ :=
  (Known.const _).both
    ((Known.const _).both (Known.all fun I => (move (obs:=obs) len D₀ I η β k).neg))

end
end CoulombR12.Admission
