import CoulombR12.PairStage.Seed

/-! Growth from a pair test, tracking the actual loss and retaining each edge floor. -/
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
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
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

def debt (w : Coordinates.Range) (A : Graph.Settings) := A.ψ/20 + Binned.extra w

structure Stage (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Λ : Finset ℝ) (β η : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (e : LocalEdge P) (I J : Full n) : Prop where
  alarm : Alarm F A Λ e
  one : Reduction.edges I = {name e}
  pay : Pays F A hn hc e (A.ψ/20)
  gr : Seeds.Grown w F.base A β η k (labels hn hc) I J

variable (st : Stage F w A Λ β η k hn hc e I J)
namespace Stage
include st

lemma mem : name e ∈ J.edgeSet := by
  apply (Set.Finite.mem_toFinset _).mp
  apply mono_edges st.gr.done.2.2.1
  rw [st.one]
  simp

include tr ep caps in
lemma total (dp : 0 ≤ δ) (p : Pays F A hn hc e δ) :
    Reduction.loss n (adjusted F A (labels hn hc)) J ≤ δ + Binned.extra w := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact Binned.debt tr caps ep st.gr (loss nn st.one dp p)

include tr ep caps in
lemma budget :
    Reduction.loss n (adjusted F A (labels hn hc)) J ≤ debt w A :=
  st.total tr ep caps (by linarith [A.pp]) st.pay

include tr ep caps fresh in
lemma paid (small : A.ψ/20 ≤ α₀) (j : Sym2 (Fin n)) (m : j ∈ J.edgeSet) :
    (n:ℝ)^(-α₀) ≤ adjusted F A (labels hn hc) j := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases q : j = name e
  · rw [q]
    exact (Real.rpow_le_rpow_of_exponent_le nn (neg_le_neg small)).trans st.pay
  have y : j ∉ I.edgeSet := by
    intro a
    have t : j ∈ Reduction.edges I := (Set.Finite.mem_toFinset _).mpr a
    simp [st.one,q] at t
  rw [Flight.grown tr st.gr caps ep j m y]
  exact (Real.rpow_le_rpow_of_exponent_le nn (neg_le_neg fresh)).trans
    (Flight.increase ep nn st.gr.done.1 j m y)

end Stage

structure Funded (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (ε η δ : ℝ) (k : ℕ) (a₀ : Specification.Route w H) (x : X) : Prop where
  ok : ready obs ε η k a₀ x
  act : Active a₀ (lim w.g k η)
  co : Compatible w F.base A β k obs.hn (obs.hc x) a₀
  total : Reduction.loss n (adjusted F A (labels obs.hn (obs.hc x))) (graphOf a₀) ≤ δ
  paid : ∀ j ∈ (graphOf a₀).edgeSet,
    (n:ℝ)^(-α₀) ≤ adjusted F A (labels obs.hn (obs.hc x)) j

end
end CoulombR12.PairStage
