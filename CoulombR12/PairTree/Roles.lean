import CoulombR12.PairTree.Block

/-! Orientation and actual launch information on the root and first retained child. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTree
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

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
variable (z : Entry obs ε η k a₀) (rk : graphNullity (graphOf a₀).coe = 0)
    (main : label a₀.q j = name z.e)
    (atM : AtMark z j) {i₀ : Sym2 (Fin n)}

open Restriction (localCost)
open TreeVolume (Config pack)
variable {B₀ K : ℝ≥0∞} {J₀ : ℕ} {E : Set (PhasePoint × RoughPin)}
    (abo : Volume.OrdinaryFees w F.base A n) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (mj : j ∈ internal a₀) (pl : Plain a₀ j)
open TreeVolume (project phaseDiff)
open IntervalPrice (view)
open IntervalTree (seat)
open Marks (start)
variable (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pair : paired a₀.q j)
    (rel : Seeds.reads (seat a₀ ρ) (obs.paths z.x) v₁ (boxScaleP0 n v) y₁)

include rk in
lemma anchor : a₀.origin.val = z.e.left := by
  rw [show a₀.origin = a₀.ξ.val from a₀.fixed ((Spread.rank_map _ a₀.conn).trans rk),z.root]

include rk main mj in
lemma ends : (a₀.turn.father j).val = z.e.left ∧ (a₀.turn.child j).val = z.e.right := by
  have eq := WindowTest.father (a:=a₀) (u₁:=⟨j,(Chords.inside_mem _).mp mj⟩) rk main z.root
  change a₀.turn.father j = a₀.ξ.val at eq
  have a : (a₀.turn.father j).val = z.e.left := congrArg Subtype.val eq |>.trans z.root
  have b := (RepeatPins.names a₀ j).symm.trans main
  refine ⟨a,?_⟩
  rcases Sym2.eq_iff.mp b with h|h
  · exact False.elim ((a₀.turn.ne j) (h.1.trans a.symm))
  exact h.1

include rk rel in
lemma root : y₁.2 = history (obs.paths z.x) (pin ρ) z.e.left := by
  rw [rel.root]
  change history _ ((view a₀ ρ v₁).L.anchor a₀.origin) a₀.origin.val = _
  rw [IntervalPrice.rooted rk,anchor z rk]

include rk main mj pair rel in
lemma exact_pair :
    y₁.1 j = history (obs.paths z.x) (pin ρ) z.e.right -
      history (obs.paths z.x) (pin ρ) z.e.left := by
  have e := ends z rk main mj
  rw [IntervalPrice.measured rk main z.root mj rel pair,phaseDiff,e.1,e.2]

include atM info pair in
lemma seen (rel₀ : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
    v₁ (boxScaleP0 n v) y₁) :
    (y₁.2,(v₁ j,y₁.1 j)) ∈ launchSet F A S n := by
  have m := (Finset.mem_filter.mp atM.2.2.has).1
  have read₀ : Seeds.reads (seat a₀ 0) (obs.paths z.x) v₁ (boxScaleP0 n v) y₁ := rel₀
  have h := atM.2.1
  change Marks.mark F.base (obs.paths z.x).N A.ψ (history (obs.paths z.x) 0 z.e.left)
    (history (obs.paths z.x) 0 z.e.right) at h
  rw [(obs.first z.x).setup.size,obs.initial] at h
  change DatedPin.rebase F 0 (y₁.2,y₁.1 j) ∈ Initial.ticket F n A.ψ (Initial.inner F S n)
  rw [rebase_zero,root z atM.1 read₀,exact_pair z atM.1 (named z atM) m pair read₀,pin,max_self,
    obs.initial,add_sub_cancel]
  exact ⟨(info.init _ _).2,(info.init _ _).2,(Initial.flip_mark F.base _ _ _ _).mp h⟩

end
end CoulombR12.PairTree
