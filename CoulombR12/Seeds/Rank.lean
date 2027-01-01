import CoulombR12.Budget.Plain
import CoulombR3.Section3.SeedSummation
import CoulombR12.Specified.Intact

/-! Marks stay on the retained tree under any admissible prescribed removal. -/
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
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

lemma rank_eq (v₁ : Moments.Lane cal A w Λ d M i P)
    (bound : Ordering.Bounds w cal A k K d n)
    (res : Ordering.Result w B A k i hn hc m q₀)
    (permit : Ordering.Permit w B A β k hn hc m)
    (f : ∀ e ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc e) ↔ e ∈ U) :
    Pins.rankH (flags B A.ψ (labels hn hc)) H = rank q₀ U ∧
    rank q₀ U = (chords q₀).card + (Anchors.marks q₀ U).card := by
  have t : ∀ e ∈ H.edgeSet, e ∈ flags B A.ψ (labels hn hc) → e ∈ retained H q₀.tree := by
    intro e m h
    obtain ⟨j,hj,_,z⟩ := Ordering.all_marks v₁ bound res permit m ((Plain.flag m).mp h)
    exact Finset.mem_image.mpr ⟨j,SimpleGraph.mem_edgeFinset.mpr z,hj⟩
  have a : taxCount U q₀ ∅ id = (Anchors.marks q₀ U).card := by
    unfold taxCount Anchors.marks
    congr 1
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,discounted,id_eq,
      Set.notMem_empty,not_false_eq_true,and_true]
    refine ⟨And.right,fun m => ⟨not_not.mpr ?_,m⟩⟩
    exact (Ordering.survives v₁ bound res permit (edgeSet_mono res.sub.2 e.2)
      ((f _ (mem_label res.sub.2 e)).mpr m)).1
  rw [FirstEquality.tax_split res.sub.2 res.tree _ t,rank,a,FirstEquality.card_chords]
  refine ⟨?_,rfl⟩
  congr 2
  ext e
  simp only [Anchors.marks,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (Plain.flag (mem_label res.sub.2 e)).trans (f _ (mem_label res.sub.2 e))


lemma kept (v₁ : Moments.Lane cal A w Λ d M i P)
    (bound : Ordering.Bounds w cal A k K d n)
    (res : Ordering.Result w B A k i hn hc m q₀)
    (permit : Ordering.Permit w B A β k hn hc m)
    (sub : U ⊆ H.edgeSet)
    (f : ∀ e ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc e) ↔ e ∈ U) :
    Specification.Kept q₀ U := by
  intro e m
  obtain ⟨j,hj,a,b⟩ := Ordering.all_marks v₁ bound res permit (sub m) ((f _ (sub m)).mpr m)
  exact ⟨⟨j,b⟩,hj,not_not.mpr a⟩

end
end CoulombR12.Seeds
