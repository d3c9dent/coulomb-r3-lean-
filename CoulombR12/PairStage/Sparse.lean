import CoulombR12.PairStage.Stage

/-! Dichotomy for a graph with marks. In the single-mark case all remaining edges retain physical lower bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairStage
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
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)

structure Lone (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (ε η δ χ : ℝ) (k : ℕ) (a₀ : Specification.Route w H) (x : X) (j : Ed a₀.q) : Prop
    extends Funded obs ε η δ k a₀ x where
  has : j ∈ marks a₀
  only : Plain a₀ j
  sparse : Sparse F A a₀ obs.hn (obs.hc x) (label a₀.q j) χ α₀

variable (z : Funded obs ε η δ k a₀ x₁)

include z in
lemma Funded.lone (nr : ¬Rich F A a₀ χ obs.hn (obs.hc x₁))
    (has : j ∈ marks a₀) : Lone obs ε η δ χ k a₀ x₁ j := by
  have u : (marks a₀).card ≤ 1 := by
    have : ¬ 2 ≤ (marks a₀).card := fun h => nr (.inl h)
    omega
  have one : ∀ i ∈ marks a₀, i = j := fun _ h => Finset.card_le_one.mp u _ h _ has
  have off (i) (m : i ∈ (graphOf a₀).edgeSet) (ne : i ≠ label a₀.q j) :
      ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc x₁) i) := by
    intro h
    obtain ⟨l,a,g⟩ := IntervalRemaining.internal_mark z.co m h
    exact ne (g.symm.trans (congrArg _ (one l a)))
  refine ⟨z,has,?_,fun i m a => le_of_not_ge fun h =>
    nr (.inr ⟨i,m,off i m a,h⟩),off,?_⟩
  · intro i m n
    have g : ¬tagged a₀.F a₀.q i := fun h => n (one i (Finset.mem_filter.mpr ⟨m,h⟩))
    exact ⟨g,mt (IntervalPrice.pair_tag z.co i) g⟩
  intro i m n _
  simpa only [adjusted,ite_eq_right (off i m n)] using z.paid i m

include z in
lemma Funded.unmarked (empty : marks a₀ = ∅) (i : Sym2 (Fin n))
    (m : i ∈ (graphOf a₀).edgeSet) :
    ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc x₁) i) := by
  intro a
  obtain ⟨j,y,_⟩ := IntervalRemaining.internal_mark z.co m a
  simp [empty] at y

def Captured (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M v : ℝ) (k b : ℕ) (a₀ : Specification.Route w H) (x : X) (V : Set (Test a₀)) :=
  ∃ u ∈ V, u.Captures obs d M v k b x 1

end
end CoulombR12.PairStage
