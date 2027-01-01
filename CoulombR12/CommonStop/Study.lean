import CoulombR12.CommonStop.BridgeLoss

/-! Common parameters, initial events and charges for the probability propositions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CommonStop
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Admissible returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
open Hierarchy (Coarse Fine mu)
open CoulombR3.Section4.Rates (below linear rank_cap rank_gaps coarseRank lastRank positive)
variable {ψ lam : ℝ} {K G : ℕ}
set_option maxRecDepth 4096
open Assembly (Terms)
open CoulombR3.Section3.Stop (Decay)
open CoulombR3.Section4.Marginal (Free)

/-- Choices made once in the common stopping argument.  The graph, test
and survey parameters are independent of n. The sets indexed by n are the
fan event and the one-particle safe sets. -/
structure Study (F : FlowData a σ) (W : Weights) (e : ℝ) where
  w : Coordinates.Range
  A : Graph.Settings
  cal : Calibration F.base
  Λ : Finset ℝ
  S : Threshold W (Initial.law F.extended)
  c : ℝ
  d₁ : ℝ
  D₁ : ℝ
  m : ℕ
  M₀ : ℕ
  G : ∀ n, Set (State n)
  J : ℕ → Set PhasePoint
  Z : ℝ
  D : ℝ
  d : ℝ
  ε : ℝ
  θ : ℝ
  β : ℝ
  v : ℝ
  η : ℝ
  τ : ℝ
  k : ℕ
  b : ℕ
  r : ℕ
  dp : 0 < D
  hd : w.δ < e
  hg : 4*w.γ < e
  par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G
  inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b
  terms : Terms w A Λ θ v η τ d ε k r M₀
  ranked : Ranks.Enough r
  safe : ∀ᶠ n in atTop, Measured.safe F n (J n)
  start : High F.extended (fun _ => Monitor.Entry F w A β)
  extra : High F.extended (launch F S G J)
  costs : Monitor.Costs F w A D Z Λ (monitor F S c d₁ D₁ m) β (launch F S G J)
  limits : Scales.maximum w ≤ 2*w.p.lam
  vary : ∀ {d' : ℝ}, Scales.maximum w ≤ d' → d' ≤ 2*w.p.lam →
    Seeds.Inputs F w cal A Λ d ε D Z β d' η k b ∧ Seeds.affordable w d'

end
end CoulombR12.CommonStop
