import CoulombR12.OtherEdge.Tree

/-! Separate the two outstanding tests on the marked edge from tests on entirely unmarked graphs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OtherEdge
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
open ChordSection (Info zone)
open Admission (witnesses extract Eligible)
open Selection (decode)
open TreeVolume (project pack)
variable {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁} {h : Anchor.Mount a₀}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ δ μ₁)
    (z : PairStage.Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    {u₀ : a₀.J.verts} (free : h.free u₀)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (more : T₁ ⊆ area obs d M ε η μ₁ k (b+1) h u₀)
open PairStage (Lone Funded Captured upper measurable_upper debt Entry)
open ChordFlight (mem idx_ne)
open VelocityTest (code)

variable {Y₁ Y₂ : ℝ≥0∞}
    (lg : PairStage.Log cal A n γ) (small : γ ≤ A.ψ/40)
    (sm : A.ψ/20 ≤ μ₁) (lag : 2*FineGate.delay n ≤ cell σ F.base.L0)
    (m₀ : MarkCost.Margin w A v θ τ (debt w A) μ₁)

def AtMark (z : Entry obs ε η k a₀) (j : Ed a₀.q) :=
  graphNullity (graphOf a₀).coe = 0 ∧ Marks.marked F.base A.ψ z.e ∧
    Lone obs ε η (debt w A) μ₁ k a₀ z.x j

def SelfTest (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε θ v η C : ℝ) (k b : ℕ) (L : ℝ≥0∞) :=
  ∀ {H : Full n} (a₀ : Specification.Route w H), ∃ V : Set (Test a₀),
    Issued obs M ε Z v C θ η k b L V ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j → z.done d M v b V

def NoMark (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε θ v η C : ℝ) (k b : ℕ) (L : ℝ≥0∞) :=
  ∀ {H : Full n} (a₀ : Specification.Route w H), marks a₀ = ∅ →
    ∃ V : Set (Test a₀), Issued obs M ε Z v C θ η k b L V ∧
      ∀ z : Entry obs ε η k a₀, z.done d M v b V

include pay info price box vp m₀ lg small sm lag in
theorem reduce (self : SelfTest obs d M ε θ v η C k b Y₁)
    (empty : NoMark obs d M ε θ v η C k b Y₂) :
    PairStage.Remains obs d M ε θ v η C k b (IntervalChord.budget w F.base A k η + (Y₁ + Y₂)) := by
  intro H a₀
  obtain ⟨U,i,a,f⟩ := cover pay info price box vp lg small sm lag m₀ a₀
  rcases (marks a₀).eq_empty_or_nonempty with e|h
  · obtain ⟨V,p,t⟩ := empty a₀ e
    exact ⟨U ∪ V,IntervalPool.join i (p.more le_add_self),
      a.mono subset_union_left,fun c _ => c.extend (t c) subset_union_right⟩
  obtain ⟨V,p,t⟩ := self a₀
  refine ⟨U ∪ V,IntervalPool.join i (p.more le_self_add),a.mono subset_union_left,?_⟩
  intro c r
  obtain ⟨rk,j,x⟩ := r.resolve_left h.ne_empty
  by_cases y : Marks.marked F.base A.ψ c.e
  · exact c.extend (t c j ⟨rk,y,x⟩) subset_union_right
  exact c.extend (f c j ⟨rk,y,x⟩) subset_union_left

end
end CoulombR12.OtherEdge
