import CoulombR12.ForceGap.Sharp

/-! Uniform control for off-pair primitives and the full mutual impulse. -/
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

structure Control (B : VlasovBackground) (w : Coordinates.Range) (A : Graph.Settings)
    (τ : ℝ) (P : GroupSystem n) : Prop where
  external : ∀ e : LocalEdge P, ∀ δ : ℝ, 0 ≤ δ → Marks.low e B.T A.Tbar A.A δ →
    signal B e P.t₁ ≤ Marks.constant B w.β * raw P.N (δ/2+τ)
  direct : ∀ e : LocalEdge P, ∀ q δ : ℝ, 0 < q → q*Marks.weight e B.T A.Tbar A.A ≤ P.N^δ →
    Repeat.impulse P.N P.t₁ (Repeat.radius e) ≤ bulkTraceConst B w.β * wide P.N (δ/2+τ) q

variable {Ω' : Type*} [MeasurableSpace Ω'] {S₀ : CharacteristicSample B n Ω'} {o₀ : Ω'}

lemma control (data : Marks.Data B S₀ o₀ s P w.β w.γ A.A C₀ A.Tbar)
    (fac : Fraction A P.N τ) (margin : Marks.Margin A.A C₀ w.γ τ P.N n) :
    Control B w A τ P := by
  have bp := bulkTraceConst_pos B w.β
  constructor
  · intro e δ h low
    have h₁ := Individual.both data.physical margin.nat A.ap A.tp data.bulk.1 data.bulk.2.1
      (data.retained margin.nat) e low
    have l : raw P.N τ ≤ raw P.N (δ/2+τ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [fac.large] : 1 ≤ P.N) (by linarith)
    exact h₁.trans ((add_le_add (margin.rem.trans l)
      (mul_le_mul_of_nonneg_left (small fac (le_refl (P.N^δ))) (by positivity))).trans_eq
        (by unfold Marks.constant;ring))
  intro e q δ qp r
  have g := data.trace margin.nat e
  have c := Repeat.regular e data.physical.2.2.1 le_rfl
  rw [Marks.weight,LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right
    data.physical.2.2.1 e.property.2 c.pos B.hT A.tp A.ap margin.three data.ht] at r
  exact (Repeat.impulse_le e data.physical.2.2.1 le_rfl).trans (g.2.trans
    (mul_le_mul_of_nonneg_left (trace fac qp r) bp.le))

end
end CoulombR12.ForceGap
