import CoulombR12.SpreadDetails.Bound
import CoulombR12.SpreadIntegral.Tree

/-! The actual inverse weights eliminate M in the normalized chord estimate. Keep the power loss and the bridge count in both branches of the final payment. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpreadDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open TreeVolume (label)
open Seeds (graphOf)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
open Returns (Weights Threshold)
open Comparison (monitor)
open Monitor (Observation)
open CoulombR12.Tree (μ₁)
open SimpleGraph
open CycleBill (Point)
open CycleGuide (Light)
open CycleInvoice (Price alpha beta tax)
open VelocityTest (keptSet Two)
open Spread (retained_of_ne)
open CycleTree (At eq_at le_at at_le top runner debt available eligible expo big)
open CycleActual (leg)
open Passages.Individual (Isolated)
open CycleLarge
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ δ : ℝ} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {a₀ : Specification.Route w H} {C : ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (caps : 4*w.α < min A.κ (10*A.a))
    (x₁ : Point obs cal d M ε v η k b a₀)
    (pol : Policy w θ v η τ)
    (force : ForceGap.Uniform F w A τ n) (sm : OtherLarge.Small F.base w A τ n)
    {f₁ : Sym2 (Fin n)}

variable {Λ₀ C₀ Y : ℝ≥0∞} {a₁ a₂ : ℝ}

lemma cancel (hn : 0 < (n:ℝ)) (tree : Λ₀ ≤ power n (-χ)*power n a₂)
    (integral : Y ≤ C₀*power n (-1+χ+2*a₁+2*τ)) :
    Λ₀*Y ≤ C₀*power n (-1+a₂+2*a₁+2*τ) := by
  refine (mul_le_mul' tree integral).trans_eq ?_
  rw [mul_left_comm,mul_assoc (power ..),←power_plus hn,←power_plus hn]
  congr 2
  ring

include pay caps pol force sm in
theorem single_cost (rk : graphNullity (graphOf a₀).coe ≤ 1) (ad : rankCut x₁)
    (h : reaches x₁ χ) (integral : Y ≤ C₀*power n (-1+χ+2*alpha x₁+2*τ)) :
    x₁.cost*Y ≤ C₀*power n (-1-beta x₁+2*alpha x₁+2*τ) :=
  cancel (zero_lt_one.trans (big obs.hn)) (single pay caps x₁ pol force sm rk ad h).1 integral

include caps pol in
theorem twin_cost (cut : LightCut x₁) (tw : Two (graphOf a₀) x₁.wt ((n:ℝ)^μ₁))
    (h : reaches x₁ χ) (integral : Y ≤ C₀*power n (-1+χ+2*alpha x₁+2*τ)) :
    x₁.cost*Y ≤ C₀*power n (-1-μ₁+TwoWeights.loss w+2*alpha x₁+2*τ) := by
  rw [show -1-μ₁+TwoWeights.loss w = -1+(-μ₁+TwoWeights.loss w) by ring]
  exact cancel (zero_lt_one.trans (big obs.hn)) (twin caps x₁ pol cut tw h).1 integral

theorem margin (hn : 1 ≤ (n:ℝ)) (q : C₀ ≤ power n ε)
    (u : Y ≤ C₀*power n (-1+a₂+2*a₁+2*τ))
    (room : ε+a₂+2*a₁+12*τ+12*d*v ≤ 0) :
    Y ≤ power n (-1-10*τ-12*d*v) := by
  refine u.trans ((mul_le_mul' q le_rfl).trans ?_)
  rw [←power_plus (zero_lt_one.trans_le hn)]
  exact power_le hn (by linarith)

theorem high (hn : 1 ≤ (n:ℝ)) (q : C₀ ≤ power n ε)
    (u : Λ₀ ≤ power n (-1+3*τ+a₂)) (room : ε+a₂+13*τ+12*d*v ≤ 0) :
    Λ₀*C₀ ≤ power n (-1-10*τ-12*d*v) := by
  refine (mul_le_mul' u q).trans ?_
  rw [←power_plus (zero_lt_one.trans_le hn)]
  exact power_le hn (by linarith)

end
end CoulombR12.SpreadDetails
