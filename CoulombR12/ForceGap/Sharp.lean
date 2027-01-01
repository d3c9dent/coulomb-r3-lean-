import CoulombR12.PairTree.BlockTest

/-! Keep the square root of a given weight threshold and pay the logarithm separately. -/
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

structure Fraction (A : Graph.Settings) (N τ : ℝ) : Prop where
  large : 3 ≤ N
  log : A.A * Real.log N ≤ N^(2*τ)

lemma fraction (A : Graph.Settings) (a : 0 < τ) :
    ∀ᶠ N : ℝ in atTop, Fraction A N τ := by
  filter_upwards [eventually_ge_atTop (3:ℝ),
    eventually_log_lt_power (by positivity : 0 < 2*τ) A.ap] with N l g
  exact ⟨l,g.le⟩

variable (m₁ : Fraction A N τ)
include m₁

lemma trace (qp : 0 < q) (h : q*W₀ ≤ N^δ) :
    Real.sqrt (A.A*Real.log N*W₀/N) ≤ wide N (δ/2+τ) q := by
  have z := m₁.large
  have np : 0 < N := by linarith
  have av := A.ap
  have lp := log_pos_of_three_le z
  refine Real.sqrt_le_iff.mpr ⟨(Marks.wide_pos np qp).le,?_⟩
  rw [wide,mul_pow,Passages.radius_sq np qp,←Real.rpow_mul_natCast np.le,
    show (δ/2+τ)*↑(2:ℕ) = 2*τ+δ by push_cast;ring,Real.rpow_add np]
  have b : A.A * Real.log N * (q * W₀) ≤ N^(2*τ) * N^δ :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right m₁.log (by positivity))
  field_simp
  linarith only [b]

lemma small (h : W₀ ≤ N^δ) :
    Real.sqrt (A.A*Real.log N*W₀/N) ≤ raw N (δ/2+τ) := by
  have z := m₁.large
  have np : 0 < N := by linarith
  have a := trace m₁ zero_lt_one (by rwa [one_mul] : 1*W₀ ≤ N^δ)
  rw [raw,Real.rpow_add np,Real.rpow_neg np.le,←Real.sqrt_eq_rpow]
  rwa [wide,Passages.radius,Real.sqrt_one,div_one] at a

end
end CoulombR12.ForceGap
