import CoulombR12.Hierarchy.Choice
import CoulombR3.Section4.RatesRanks

/-! Choose the rank and cell losses uniformly in the subsequent tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Exponents
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Hypotheses returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
open Hierarchy (Coarse Fine mu)
open CoulombR3.Section4.Rates (below linear rank_cap rank_gaps coarseRank lastRank positive)
variable {ψ lam : ℝ} {K G : ℕ}

/-- This rank is chosen with knowledge of the uniform fan index only. -/
lemma ranks (M₀ : ℕ) :
    ∃ r K : ℕ, Ranks.Enough r ∧ 10 ≤ K ∧ 10^4*(Ranks.limit r M₀:ℝ)/d₀ < K ∧
      4/(K:ℝ) < α₀/4 ∧ 2 ≤ Opening.rate*K := by
  obtain ⟨r,hr⟩ := Ranks.enough
  obtain ⟨K,H⟩ := exists_nat_gt (max 10 (max (10^4*(Ranks.limit r M₀:ℝ)/d₀)
    (max (4/(α₀/4)) (2/Opening.rate))))
  obtain ⟨t,v⟩ := max_lt_iff.mp H
  obtain ⟨s,y⟩ := max_lt_iff.mp v
  obtain ⟨x,z⟩ := max_lt_iff.mp y
  have kp : 0 < (K:ℝ) := by linarith
  have ap : 0 < α₀/4 := by linarith [mu.1,mu.2.2.2.1]
  refine ⟨r,K,hr,by exact_mod_cast t.le,s,(div_lt_iff₀ kp).mpr ?_,?_⟩
  · linarith only [(div_lt_iff₀ ap).mp x]
  linarith only [(div_lt_iff₀ Opening.rate_pos).mp z]

lemma weights (G : ℕ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 10^(-8:ℤ) ∧ 100*lam < 10^(-5:ℤ) ∧
      lam ≤ μ₁/10^8 ∧ ((G:ℝ)*35)*lam < d₀/100 := by
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  filter_upwards [positive,below (by norm_num : (0:ℝ) < 10^(-8:ℤ)),
    linear (by norm_num : (0:ℝ) < 10^(-5:ℤ)) 100,below (by positivity [mu.1] : 0 < μ₁/10^8),
    linear (by positivity [Tree.pos] : 0 < d₀/100) ((G:ℝ)*35)] with x xp xl xs xt xg
  exact ⟨xp,xl,xs,xt.le,xg⟩

lemma inflation (F : FlowData a σ) (lp : 0 < lam) :
    ∃ ψ : ℝ, 0 < ψ ∧ 10^6*ψ ≤ lam/1000000 ∧ Graph.inflation F.base ψ ≤ Initial.ud/4 := by
  let B := F.base
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  filter_upwards [positive,linear (by positivity : 0 < lam/1000000) (10^6),
    linear (by positivity [Initial.ud_pos] : 0 < Initial.ud/4)
      (100*((Passages.count B.T (cell B.T B.L0):ℝ)+1)*100)] with x xp xl xu
  refine ⟨xp,xl.le,?_⟩
  rw [mul_assoc _ 100 x] at xu
  exact xu.le

end
end CoulombR12.Exponents
