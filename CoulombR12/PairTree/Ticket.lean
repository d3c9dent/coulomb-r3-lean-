import CoulombR12.PairTree.Neighbor

/-! Actual time-zero mark on the two measured phases of a rooted block. -/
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

open Interior (size)
open Initial (inner ticket forecast)
open Returns.Chart (Twin)
open DatedPin (rebase rebase_preserves)
open Marks (cutoff speed)

def starting (F : FlowData a σ) (A : Graph.Settings)
    (S : Threshold W (Initial.law F.extended)) (n : ℕ) :=
  rebase F 0 ⁻¹' ticket F n A.ψ (inner F S n)

lemma start_meas : MeasurableSet (starting F A S n) :=
  (Initial.ticket_meas F _ _ (Initial.inner_compact F S n).measurableSet).preimage
    (rebase_preserves F F.origin).measurable

lemma rebase_zero (F : FlowData a σ) (x y : PhasePoint) :
    rebase F 0 (x,y) = (x+y,x) := by
  simp [rebase,MarkPins.child,F.toDensity.move_self F.origin]

def baseFee (F : FlowData a σ) := size F.c₀ * Interior.size 1

lemma nn (F : FlowData a σ) : baseFee F ≠ ⊤ :=
  ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    (isCompact_closedBall _ _).measure_lt_top.ne

lemma slow {A : Graph.Settings} (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (h : cutoff n A.ψ < 1) :
    starting F A S n ⊆
      (closedBall 0 F.c₀ ×ˢ closedBall 0 (cutoff n A.ψ)) ∪
        (rebase F 0 ⁻¹' forecast F n A.ψ (inner F S n)) := by
  rintro ⟨x,y⟩ a
  change rebase F 0 (x,y) ∈ ticket F n A.ψ (inner F S n) at a
  rw [rebase_zero] at a
  by_cases m : speed n (x+y) x ≤ cutoff n A.ψ
  · refine .inl ⟨Initial.inner_bound F S n a.2.1,mem_closedBall_zero_iff.mpr ?_⟩
    have u := (min_le_iff.mp m).resolve_left (not_le.mpr h)
    have v := (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans u
    simp only [Marks.gap,Prod.fst_add,Prod.snd_add,add_sub_cancel_left] at v
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans v
  right
  rw [Set.mem_preimage,rebase_zero]
  exact ⟨a.1,a.2.1,lt_of_not_ge m,a.2.2⟩

lemma slow_size (F : FlowData a σ) (A : Graph.Settings) (n : ℕ) (p : 0 < (n:ℝ)) :
    volume (closedBall (0:PhasePoint) F.c₀ ×ˢ closedBall (0:PhasePoint) (cutoff n A.ψ)) =
      baseFee F * power n (-2+60*A.ψ) := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  change size F.c₀ * size (cutoff n A.ψ) = _
  have h := Interior.size_pow (show (0:ℝ) ≤ 1 by norm_num)
    (Initial.cutoff_pos p A.ψ).le
  rw [one_mul,Marks.cutoff,← Real.rpow_mul_natCast p.le] at h
  rw [Marks.cutoff,h,←mul_assoc]
  unfold baseFee FirstEquality.power
  push_cast
  ring_nf

end
end CoulombR12.PairTree
