import CoulombR12.Returns.Selected
import CoulombR12.PairCost.Theorem
import CoulombR3.Section3.SpreadMonotone

/-! Both alternatives of the cycle alarm with the original quantile span and graph weights. -/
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

structure Stage (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (β η : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (i₁ i₂ : ℕ) (I J : Full n) (E : Finset (Sym2 (Fin n))) : Prop where
  row : i₁ ≤ w.g
  col : i₂ < w.J
  seed : Reduction.Seed n (Graph.sums F.base A (labels hn hc) P.t₁) k I
  gr : Seeds.Grown w F.base A β η k (labels hn hc) I J
  cost : Reduction.loss n (Graph.sums F.base A (labels hn hc) P.t₁) I ≤ w.α
  floor : ∀ j ∈ I.edgeSet, (n:ℝ)^(-Scales.lo w i₁ i₂) ≤ Graph.sums F.base A (labels hn hc) P.t₁ j
  cy : loopSet ⊤ E
  sub : (↑E : Set _) ⊆ I.edgeSet
  full : 1 ≤ graphNullity I.coe
  single : graphNullity I.coe ≤ 1 → I.edgeSet = ↑E ∧
    ∀ j ∈ E, (n:ℝ)^(Scales.hi w i₁ i₂) ≤ Graph.sums F.base A (labels hn hc) P.t₁ j
  span : ∀ h : E.Nonempty, (n:ℝ)^(-(2*Scales.lo w i₁ i₂)) ≤
    cycleSpan (Moments.clock F.base A ∘ labels hn hc) E h *
      cycleMinWeight (Graph.sums F.base A (labels hn hc) P.t₁) E h

variable (st : Stage F w A β η k hn hc i₁ i₂ I J E)
namespace Stage
include st

lemma subset : (↑E : Set _) ⊆ J.edgeSet := st.sub.trans (Subgraph.edgeSet_mono st.gr.done.2.2.1)

lemma grows : graphNullity I.coe ≤ graphNullity J.coe := by
  rw [Spread.rank_formula st.seed.1,Spread.rank_formula st.gr.done.2.2.2.1]
  exact (Spread.rising st.seed.1 st.gr.done.1).2.2

lemma cyclic : graphNullity J.coe ≠ 0 := Nat.ne_of_gt (st.full.trans st.grows)

lemma one (h : graphNullity J.coe ≤ 1) :
    I.edgeSet = ↑E ∧ ∀ j ∈ E,
      (n:ℝ)^(Scales.hi w i₁ i₂) ≤ Graph.sums F.base A (labels hn hc) P.t₁ j :=
  st.single (st.grows.trans h)

lemma lower (ep : 0 < η) (j : Sym2 (Fin n)) (m : j ∈ J.edgeSet) :
    (n:ℝ)^(-(4*w.α)) ≤ Graph.sums F.base A (labels hn hc) P.t₁ j := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases q : j ∈ I.edgeSet
  · exact (Real.rpow_le_rpow_of_exponent_le nn (by
      linarith [(Scales.bounds w i₁ i₂).2.2.1,w.ha] :
        -(4*w.α) ≤ -Scales.lo w i₁ i₂)).trans (st.floor _ q)
  exact Flight.increase ep nn st.gr.done.1 j m q

end Stage

end
end CoulombR12.CycleStage
