import CoulombR12.Returns.Selected
import CoulombR12.CycleStage.Trigger

/-! Exact cancellation of the capped weights on the entire extension. A lone cycle has no loss. -/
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

variable (st : Stage F w A β η k hn hc i₁ i₂ I J E)

namespace Stage
include st

include ep in
lemma zero (h : graphNullity J.coe ≤ 1) :
    ∀ j ∈ J.edgeSet, 1 ≤ Graph.sums F.base A (labels hn hc) P.t₁ j := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨s,u⟩ := st.one h
  have bp := (Scales.bounds w i₁ i₂).1.trans (Scales.bounds w i₁ i₂).2.1
  have v := st.full
  rw [Spread.rank_formula st.seed.1] at v
  exact Spread.only_grow p ep.le st.seed.1 v (w:=Graph.sums F.base A (labels hn hc) P.t₁)
    (fun e m => (Real.one_le_rpow p bp.le).trans (u _ (show e ∈ (↑E : Set _) from s ▸ m))) st.gr.done.1
    (by rwa [←Spread.rank_formula st.gr.done.2.2.2.1])

include tr caps ep

lemma same (j : Sym2 (Fin n)) (m : j ∈ J.edgeSet) :
    adjusted F A (labels hn hc) j = Graph.sums F.base A (labels hn hc) P.t₁ j :=
  Flight.no_gain tr caps _ (st.lower ep j m)

lemma loss_eq : Reduction.loss n (adjusted F A (labels hn hc)) J =
    Reduction.loss n (Graph.sums F.base A (labels hn hc) P.t₁) J := by
  apply Finset.sum_congr rfl
  intro j m
  unfold negContrib
  rw [st.same tr ep caps j ((Set.Finite.mem_toFinset _).mp m)]

lemma no_loss (h : graphNullity J.coe ≤ 1) :
    Reduction.loss n (adjusted F A (labels hn hc)) J ≤ 0 := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [st.loss_eq tr ep caps]
  apply Finset.sum_nonpos
  intro j m
  exact max_le le_rfl (neg_nonpos.mpr (div_nonneg
    (Real.log_nonneg (st.zero ep h j ((Set.Finite.mem_toFinset _).mp m))) (Real.log_nonneg p)))

lemma budget : Reduction.loss n (adjusted F A (labels hn hc)) J ≤ w.α + Binned.extra w := by
  rw [st.loss_eq tr ep caps]
  unfold Binned.extra
  exact st.gr.done.2.2.2.2.2.trans (add_le_add_left st.cost _)

include fresh in
lemma paid (j : Sym2 (Fin n)) (m : j ∈ J.edgeSet) :
    (n:ℝ)^(-α₀) ≤ adjusted F A (labels hn hc) j := by
  rw [st.same tr ep caps _ m]
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Real.rpow_le_rpow_of_exponent_le p (neg_le_neg fresh)).trans (st.lower ep j m)

end Stage

end
end CoulombR12.CycleStage
