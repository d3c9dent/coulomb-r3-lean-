import CoulombR12.CycleStage.Lift

/-! Combine the marked and unmarked tests with one selection per admissible route. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleStage
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)

variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ (PairStage.debt w A) μ₁)
    (growth : Seeds.Growth w D Z β η k n) (tests : Pruning.Tests w β k)
    (zp : 0 ≤ A.ζ)

open Allocation (Collection Members)
open PairStage (sizes amount)

def Catalog (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε θ v η C : ℝ) (k b : ℕ)
    (L : ℝ≥0∞) (G : Collection w (sizes (n:=n))) :=
  ∀ j : Specification.Cases w n sizes,
    Issued obs M ε Z v C θ η k b (L+amount w F.base A k η) (G j) ∧ (G j).Nonempty ∧
    (∀ z : Entry obs cal ε η k j.1.2, z.done d M v b (G j)) ∧
    ∀ x, Funded obs ε η (PairStage.debt w A) k j.1.2 x → marks j.1.2 ≠ ∅ →
      graphNullity (graphOf j.1.2).coe ≠ 0 → Captured obs d M v k b j.1.2 x (G j)

variable {B₀ : ℝ≥0∞} {G : Collection w (sizes (n:=n))}
    (cat : Catalog obs cal d M ε θ v η C k b B₀ G)

include caps pay info price box vp margin in
lemma catalog (big : w.ζ < μ₁) (off : Offers obs cal d M ε θ v η C k b B₀) :
    ∃ G, Catalog obs cal d M ε θ v η C k b B₀ G := by
  choose U pu using fun j : Specification.Cases w n sizes => off j.1.2
  choose V pv using fun j : Specification.Cases w n sizes =>
    PairStage.marked_graphs caps pay info price box vp margin big j.1.2
  refine ⟨fun j => U j ∪ V j,?_⟩
  intro j
  obtain ⟨i,n,f⟩ := pu j
  obtain ⟨t,g⟩ := pv j
  refine ⟨IntervalPool.join i t,n.mono subset_union_left,fun z => ?_,fun x h m c => ?_⟩
  · obtain ⟨u,p,q⟩ := f z
    exact ⟨u,Or.inl p,q⟩
  rcases g x h with (a|a)|⟨u,p,q⟩
  · exact (m a).elim
  · exact (c a.1).elim
  exact ⟨u,Or.inr p,q⟩

include cat in
lemma focus (x : X) :
    ∃ g, Members G g ∧ ∀ j : Specification.Cases w n sizes, Captured obs d M v k b j.1.2 x (G j) →
        (g j).Captures obs d M v k b x 1 := by
  have pick (j : Specification.Cases w n sizes) :
      ∃ u ∈ G j, Captured obs d M v k b j.1.2 x (G j) → u.Captures obs d M v k b x 1 := by
    by_cases h : Captured obs d M v k b j.1.2 x (G j)
    · obtain ⟨u,p,q⟩ := h
      exact ⟨u,p,fun _ => q⟩
    obtain ⟨u,m⟩ := (cat j).2.1
    exact ⟨u,m,fun t => (h t).elim⟩
  choose g m p using pick
  exact ⟨g,m,p⟩

end
end CoulombR12.CycleStage
