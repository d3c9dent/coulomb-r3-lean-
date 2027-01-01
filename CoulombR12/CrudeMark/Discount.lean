import CoulombR12.CrudeMark.Capacity

/-! Cancel the speed and inflation, retaining a reciprocal power for the measured height. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CrudeMark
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
open TreeVolume (project pack)
open Marks (wide)
open ForceGap (price)
open PairTree (amount)
open CoulombR3.Section2.Background
variable {N q q₀ B₁ ξ : ℝ}
    (z : Entry obs ε η k a₀) (atM : AtMark z j)
    (out : ¬paired a₀.q j)
    (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (bills : ForceGap.Uniform F w A τ n)
    {t₁ : Pins.Times n}
    (ht : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc z.x))
    (rel : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
      (project a₀.q t₁) (boxScaleP0 n v) y₁)

open Volume (constant separateFactor)

def cost (A : Graph.Settings) (τ ξ : ℝ) := -1+100*A.ψ+6*τ-ξ

def Light (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (τ N : ℝ) :=
  8*A.A/cal.lower*constant w F.base A * Real.log N ^ 4 ≤ N^τ

lemma light (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (tp : 0 < τ) : ∀ᶠ N : ℝ in atTop, Light F w cal A τ N := by
  have c : 0 ≤ constant w F.base A := zero_le_one.trans (le_max_left ..)
  filter_upwards [PinMoment.log_budget tp (show
    0 ≤ 8*A.A/cal.lower*constant w F.base A by positivity [A.ap,cal.lp]) 4] with N h
  rwa [Real.rpow_zero,mul_one] at h

lemma discount (nn : 3 ≤ N) (log : Light F w cal A τ N) (qp : 0 < q)
    (yp : 0 < q₀) (u : N^ξ ≤ 2*q₀) :
    FullMark.inverse F.base A N q *
    (ENNReal.ofReal (separateFactor cal A N q₀) *
      (ENNReal.ofReal (constant w F.base A * Real.log N ^ 3) *
        ENNReal.ofReal (N^τ * wide N (price A τ) q ^ 2))) ≤
          ENNReal.ofReal (N^cost A τ ξ) := by
  have c : 0 ≤ constant w F.base A := zero_le_one.trans (le_max_left ..)
  have lp := log_pos_of_three_le nn
  have np : 0 < N := by linarith
  have a := A.ap
  have z := cal.lp
  rw [FullMark.inverse,← ENNReal.ofReal_mul (show 0 ≤ constant w F.base A * Real.log N ^ 3 by positivity),
    ←ENNReal.ofReal_mul (Volume.separate_pos cal A nn yp).le,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Initial.wide_sq np qp,separateFactor]
  let D := 8*A.A/cal.lower*constant w F.base A*Real.log N ^ 4
  have k : D * N^ξ ≤ N^τ * (2*q₀) := mul_le_mul (show D ≤ N^τ from log) u (by positivity) (by positivity)
  rw [show cost A τ ξ = τ+(τ+(-1+2*price A τ))-ξ by unfold cost ForceGap.price;ring,
      Real.rpow_sub np,Real.rpow_add np τ,Real.rpow_add np τ]
  calc
    _ = D * (N^τ * N^(-1+2*price A τ)) / (2*q₀) := by unfold D;field_simp;ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      apply le_trans (le_of_eq (show _ = D * N^ξ * (N^τ * N^(-1+2*price A τ)) by ring))
      exact (mul_le_mul_of_nonneg_right k (by positivity)).trans_eq (by ring)

end
end CoulombR12.CrudeMark
