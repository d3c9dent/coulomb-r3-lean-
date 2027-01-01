import CoulombR12.PairStage.Sparse

/-! The sparse marked column for a cyclic graph, with no weight prescribed for the marked edge. -/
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
    (z : Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

include info vp margin in
lemma bound (a₀ : Specification.Route w H) :
    power n δ * (power n (AnchorMeasure.share A v μ₁ τ) *
      SelectedPins.cost F w A (lim w.g k η) n) ≤ limit w F.base A k η * Seeds.target θ v a₀ := by
  have nn := info.sizes.nn
  have p := zero_lt_one.trans_le nn
  rw [SelectedPins.cost,←mul_assoc,←mul_assoc,mul_comm _ (ENNReal.ofReal _ ^ _),
    ←power_plus p,←power_plus p,Seeds.target,limit]
  apply mul_le_mul_right
  apply power_le nn
  unfold MarkCost.Margin at margin
  unfold AnchorMeasure.share AnchorMeasure.loss FullMark.exponent
  linarith only [margin.trans (min_le_right ..),ChordSection.spare,
    mul_le_mul_of_nonneg_left (ChordSection.main_size a₀) vp]

include info price box vp margin z cyc acc inside in
lemma column (L : Volume.Shell a₀.q) :
    ∃ G, MeasurableSet G ∧ extract a₀ '' witnesses obs a₀ v T₁ L ⊆ G ∧
      power n δ * (FullMark.inverse F.base A n (L.speed h.slot.val) *
        Interior.innerLaw (laws w cal A v L a₀.F) (internal a₀) G) ≤
          limit w F.base A k η * Seeds.target θ v a₀ := by
  obtain ⟨G,m,r,a⟩ := ChordSection.marked (L:=L) info z.only z.act.cut cyc (Seeds.size z.act.small)
    acc inside z.act.proper (Admission.borel info.len u) Set.Subset.rfl price box
      (Finset.mem_filter.mp z.has).2
  exact ⟨G,m,r,(mul_le_mul_right a _).trans (bound info vp margin a₀)⟩

end
end CoulombR12.PairStage
