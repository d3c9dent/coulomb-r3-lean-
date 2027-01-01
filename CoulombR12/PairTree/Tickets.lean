import CoulombR12.PairTree.Ticket

/-! Integrated two-launch estimate in absolute and relative initial coordinates. -/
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

theorem tickets (F : FlowData a σ) (fine : Initial.fineMark A.ψ)
    (hw : returnCondition W F.toDensity) (S : Threshold W (Initial.law F.extended)) :
    ∀ᶠ n : ℕ in atTop, volume (starting F A S n) ≤ power n (-2+61*A.ψ) := by
  obtain ⟨c,cp,buf⟩ := Initial.ready_layers F S
  have u : -2+60*A.ψ < -2+61*A.ψ := by linarith [fine.1]
  have v : -2+4*A.ψ+A.ψ < -2+61*A.ψ := by linarith [fine.1]
  filter_upwards [Initial.integrated F hw S cp F.hc₀ fine.1 fine.1,
    Initial.absorb_pair (ENNReal.toReal_nonneg (a:=baseFee F)) zero_le_one u v,
    eventually_gt_atTop (1:ℕ)] with n x b l
  have q := x _ (Initial.inner_compact F S n) (Initial.inner_bound F S n) (buf n)
  have nm : 1 < (n:ℝ) := by exact_mod_cast l
  have np := zero_lt_one.trans nm
  refine (measure_mono (slow S n (fine.cut nm))).trans ((measure_union_le _ _).trans ?_)
  rw [slow_size F A n np]
  rw [one_mul] at b
  have h := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (nn F)] at h
  apply le_trans _ h
  exact add_le_add le_rfl (((DatedPin.rebase_preserves F F.origin).measure_preimage_le _).trans
    (MarkPins.outer q.1 q.2))

end
end CoulombR12.PairTree
