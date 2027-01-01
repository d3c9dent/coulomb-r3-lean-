import CoulombR12.SpreadDetails.Tree
import CoulombR12.TwoWeights.Seed

/-! Both bounds on the actual inverse tree factor at any dyadic lower endpoint. The large-maximum branch uses exactly 1−3τ and the printed loss 500(G+1)³α. -/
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

def reaches (x : Point obs cal d M ε v η k b a₀) (M₁ : ℝ) :=
  ∃ j ∈ (graphOf a₀).edgeSet, (n:ℝ)^M₁ ≤ x.wt j

lemma maximum {j : Sym2 (Fin n)} (h : reaches x₁ χ) (l : Light x₁ (At x₁ j)) :
    χ ≤ At x₁ j := by
  obtain ⟨f,m,q⟩ := h
  exact expo obs.hn (q.trans (l f m))

lemma both (hn : 1 ≤ (n:ℝ)) {X : ℝ≥0∞} (h : X ≤ power n (-χ+δ)) :
    X ≤ power n (-χ)*power n δ ∧
    (1-3*τ ≤ χ → X ≤ power n (-1+3*τ+δ)) := by
  exact ⟨h.trans_eq (power_plus (zero_lt_one.trans_le hn) ..),
    fun m => h.trans (power_le hn (by linarith))⟩

include pay caps pol force sm in
theorem single (rk : graphNullity (graphOf a₀).coe ≤ 1) (ad : rankCut x₁)
    (h : reaches x₁ χ) :
    x₁.cost ≤ power n (-χ)*power n (-beta x₁) ∧
    (1-3*τ ≤ χ → x₁.cost ≤ power n (-1+3*τ-beta x₁)) := by
  obtain ⟨j,_,s,k⟩ := rank_one pay caps x₁ pol force sm rk ad
  have l := maximum x₁ h s
  have nn := (big obs.hn).le
  exact both nn (k.trans (power_le nn (show -(At x₁ j+beta x₁) ≤ -χ + -beta x₁ by linarith)))

include caps pol in
theorem twin (cut : LightCut x₁) (tw : Two (graphOf a₀) x₁.wt ((n:ℝ)^μ₁))
    (h : reaches x₁ χ) :
    x₁.cost ≤ power n (-χ)*power n (-μ₁+TwoWeights.loss w) ∧
    (1-3*τ ≤ χ → x₁.cost ≤ power n (-1+3*τ-μ₁+TwoWeights.loss w)) := by
  obtain ⟨j,_,s,k⟩ := rank_many caps x₁ pol cut tw
  have l := maximum x₁ h s
  have nn := (big obs.hn).le
  have u : debt w ≤ TwoWeights.loss w := TwoWeights.allowance w
  rw [show -1+3*τ-μ₁+TwoWeights.loss w = -1+3*τ+(-μ₁+TwoWeights.loss w) by ring]
  exact both nn (k.trans (power_le nn
    (show -(At x₁ j+μ₁-debt w) ≤ -χ+(-μ₁+TwoWeights.loss w) by linarith)))

end
end CoulombR12.SpreadDetails
