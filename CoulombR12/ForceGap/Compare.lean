import CoulombR12.ForceGap.Force

/-! The true phase stays within the square-root tolerance of its independent flight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceGap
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

open CoulombR3.Section2.Background
open Passages.Individual (signal g)
open Marks (raw wide)
open Restoration (single one_cont)
variable {N q W₀ ψ Ω C₀ L₀ t₀ : ℝ} {B : VlasovBackground}

def flight (B : VlasovBackground) (w : Coordinates.Range) :=
  rate B w * Real.exp (Restore.rate B)

variable (p : Restore.Actual F.base P) (fees : Control F.base w A τ P)
    (ext : Marks.low e σ A.Tbar A.A δ) (dp : 0 ≤ δ) (qp : 0 < q) (qu : q ≤ 1)
    (paid : q * Marks.weight e σ A.Tbar A.A ≤ P.N^δ)

include p fees dp ext qp qu paid in
lemma compare (side : (i = e.left ∧ l = e.right) ∨ (i = e.right ∧ l = e.left))
    (ht : t ∈ Icc 0 P.t₁) :
    ‖history P t i - F.toDensity.move 0 t (history P 0 i)‖ ≤
      flight F.base w * wide P.N (δ/2+τ) q := by
  have h := Successive.flight p (fun _ a => force p fees ext dp qp qu paid side a)
    (history P 0 i) ht
  rw [← Initial.reference F (show t ∈ Icc 0 σ from ⟨ht.1,ht.2.trans p.stop⟩)]
  rw [sub_self,norm_zero,zero_add,mul_right_comm] at h
  exact h

def price (A : Graph.Settings) (τ : ℝ) := (100*A.ψ)/2+2*τ

theorem fits (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (mp : 0 ≤ M) (tp : 0 < τ) :
    ∀ᶠ N : ℝ in atTop, ∀ q : ℝ, 0 < q →
      let X := flight F.base w * wide N (100*A.ψ/2+τ) q
      Returns.growth F.toDensity * (X+X+cal.C*(1+M)*Passages.radius N q) ≤
        wide N (price A τ) q := by
  let C := Returns.growth F.toDensity * (flight F.base w+flight F.base w+cal.C*(1+M))
  filter_upwards [(tendsto_rpow_atTop tp).eventually (eventually_ge_atTop C),
    eventually_ge_atTop (1:ℝ)] with N h nn q qp
  have np := zero_lt_one.trans_le nn
  have y := (Marks.radius_pos np qp).le
  have p : 0 ≤ 100*A.ψ/2+τ := by positivity [A.pp]
  dsimp only
  have k := le_mul_of_one_le_right y (Real.one_le_rpow nn p)
  have g := Returns.growth_pos F.toDensity
  have hp := mul_le_mul_of_nonneg_right h (Marks.wide_pos (d:=100*A.ψ/2+τ) np qp).le
  rw [show price A τ = 100*A.ψ/2+τ+τ by unfold price;ring]
  have f : 0 ≤ cal.C*(1+M) := by positivity [cal.Cp]
  apply le_trans _ (hp.trans_eq (by unfold wide;rw [Real.rpow_add np (100*A.ψ/2+τ)];ring))
  unfold C wide
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k f) g.le]

end
end CoulombR12.ForceGap
