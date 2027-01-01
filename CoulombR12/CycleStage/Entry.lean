import CoulombR12.Returns.Selected
import CoulombR12.CycleStage.Paid

/-! Unmarked cycles retain the quantile request and exactly the required outer deletion. -/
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
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.Admissible W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    (dp : 0 < D) (fine : Initial.fineMark A.ψ)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (info₀ : Info obs cal d M ε v η μ₀ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (growth : Seeds.Growth w D Z β η k n)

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

open Reduction.Blocks (embedEdge)
open Spread (onEdges removed)
open Coordinates.Range (Mode)

def demand (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Sym2 (Fin n)) :=
  if Outer.delete cal A w.p (labels hn hc j) then some j else none

structure Entry (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (ε η : ℝ) (k : ℕ) (a₀ : Specification.Route w H) where
  x : X
  I : Full n
  E : Finset (Sym2 (Fin n))
  row : ℕ
  col : ℕ
  ext : Sym2 (Fin n)
  mid : Sym2 (Fin n)
  U : Set ℝ
  V : Set ℝ
  ne : E.Nonempty
  st : Stage F w A β η k obs.hn (obs.hc x) row col I (graphOf a₀) E
  clear : ∀ j ∈ (graphOf a₀).edgeSet, ¬Marks.marked F.base A.ψ (labels obs.hn (obs.hc x) j)
  plan : Outer.Span F.base A (labels obs.hn (obs.hc x)) E
    (Outer.delta F.base A (labels obs.hn (obs.hc x)) E ne) ext mid U V
  cut : removed a₀ = demand cal w A obs.hn (obs.hc x) ext
  ok : ready obs ε η k a₀ x
  co : Compatible w F.base A β k obs.hn (obs.hc x) a₀

variable (z : Entry obs cal ε η k a₀)
namespace Entry
include z
lemma small : (graphOf a₀).edgeSet.ncard ≤ lim w.g k η :=
  z.st.gr.done.2.2.2.2.1

lemma plain : marks a₀ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j m
  obtain ⟨i,u⟩ := Finset.mem_filter.mp m
  exact z.clear _ (Finset.mem_filter.mp i).2
    ((z.co.dist _ (FirstEquality.mem_label a₀.span j)).mpr u)

lemma no_cut (h : ¬Outer.delete cal A w.p (labels obs.hn (obs.hc z.x) z.ext)) :
    a₀.cut = none :=
  Option.map_eq_none_iff.mp (z.cut.trans (ite_eq_right h))

lemma cut_at (h : Outer.delete cal A w.p (labels obs.hn (obs.hc z.x) z.ext)) :
    removed a₀ = some z.ext := z.cut.trans (ite_eq_left h)

end Entry

def Entry.done (z : Entry obs cal ε η k a₀) (d M v : ℝ) (b : ℕ) (V : Set (Test a₀)) :=
  Captured obs d M v k b a₀ z.x V

def Offers (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε θ v η C : ℝ) (k b : ℕ) (L : ℝ≥0∞) :=
  ∀ {H : Full n} (a₀ : Specification.Route w H), ∃ V : Set (Test a₀),
    Issued obs M ε Z v C θ η k b L V ∧ V.Nonempty ∧
      ∀ z : Entry obs cal ε η k a₀, z.done d M v b V

end
end CoulombR12.CycleStage
