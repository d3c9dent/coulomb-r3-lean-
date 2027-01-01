import CoulombR12.Hierarchy.Pair

/-! Prove the row separation inequality and discharge the remaining stopped estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hierarchy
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
variable {ψ x : ℝ}
open Scales (levels)
open VelocityTest (Row)
open Interior (overhead)

variable (p : Coarse w A.ψ r M₀) (h : Fine w τ ε) (u : Link w A)

lemma slack (w : Coordinates.Range) (i j : ℕ) :
    4 * Scales.lo w i j ≤ Scales.hi w i j := by
  obtain ⟨a,b,_,c⟩ := Scales.bounds w i j
  have y : Scales.lo w i j * (Sync.size w.g (Scales.hi w i j) : ℝ) < 1/100 :=
    c.trans_le (min_le_right ..)
  have bp := a.trans b
  have m : 1 ≤ (Sync.size w.g (Scales.hi w i j):ℝ)*Scales.hi w i j :=
    le_trans (show (1:ℝ) ≤ 10^4*((w.g:ℝ)+1)^2 from by
      nlinarith [Nat.cast_nonneg (α:=ℝ) w.g])
      ((div_le_iff₀ bp).mp (by unfold Sync.size; exact Nat.le_ceil _))
  have l := mul_le_mul_of_nonneg_left m a.le
  nlinarith [mul_lt_mul_of_pos_right y bp]

include p h
lemma cycle : CycleLarge.Policy w τ w.p.nu τ τ := by
  have s := p.tiny
  have d := h.nu
  have u := p.fine
  refine ⟨h.tp,w.p.hnu_pos,h.tp,h.tp,max_le w,?_,?_,?_⟩
  · unfold CycleLarge.cutoff
    linarith only [p.lam,mu.1]
  · unfold CycleLarge.cutoff CycleTree.debt
    linarith only [p.counted h,s,d,u,p.alpha,p.extra,mu.1]
  intro i hi j hj
  have l := h.rows i hi j hj
  exact ⟨by linarith [h.tp],by linarith only [l,slack w i j,h.tp]⟩

include u in
theorem terms (steps : 300 ≤ k) : Assembly.Terms w A (list w) τ w.p.nu τ τ τ ε k r M₀ :=
  ⟨p.plain_cost,p.charge,by linarith [h.slack,h.tp],listed w,physical p h u,launch p h u steps,
    pair p h u,cycle p h,by linarith [p.alpha,A.pp],h.gamma⟩

end
end CoulombR12.Hierarchy
