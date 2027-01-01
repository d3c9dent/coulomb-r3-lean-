import CoulombR12.Hierarchy.Common

/-! Pay for the repeated-pair and every interval-angle test with the same exponents. -/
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

include p h u
lemma repeated : RepeatCost.Terms w A τ w.p.nu τ τ τ := by
  have a := p.first
  have b := p.fine
  have d := h.nu
  have f := p.lam
  have c := mu.2.2.2.2.1
  have j := cost p
  refine ⟨h.tp,w.p.hnu_pos,by linarith,h.tp,?_,?_,
    mark p h (by linarith [mu.1]) (by linarith)⟩
  · refine ⟨h.tp,by linarith,caps p u,by linarith,by linarith [max_le w],?_,?_,by linarith⟩
    · unfold LocalTestParams.sigma Monitor.h₀
      linarith
    linarith [mu.2.2.2.1,mu.1]
  unfold RepeatVolume.Margin LocalTestParams.sigma
  linarith only [p.counted h,j,f,overhead_small p,p.tiny,mu.1,mu.2.1,mu.2.2.1]

lemma interval {i : ℕ} (m : i ≤ w.g+1) :
    IntervalCost.Terms w A (Scales.params w i) τ w.p.nu τ τ τ := by
  have a := p.first
  have f := p.fine
  have t := lower h m
  have b := upper w i
  have l := p.lam
  have u₀ : (Scales.params w i).nu = levels w i := rfl
  have k : (Scales.params w i).lamStar = 100*w.p.lam := p.stars
  have q : IntervalMarks.allowance w (Scales.params w i) ≤ μ₁/4 := by
    rw [IntervalMarks.allowance,k,LocalTestParams.chi,u₀]
    linarith only [b,p.tiny,p.extra,l,f,mu.1]
  refine ⟨h.tp,w.p.hnu_pos,h.tp,h.tp,caps p u,p.level,p.fresh,?_,by linarith,
    by rw [u₀];linarith [h.tp],by rw [u₀];linarith [h.tp],
    mark p h (by linarith [mu.1]) le_rfl,?_⟩
  · rw [LocalTestParams.chi,u₀,w.p.a_eq]
    linarith only [f,b,p.tiny,l,mu.2.2.2.1,mu.1]
  unfold IntervalQuick.Margin
  rw [LocalTestParams.chi,u₀]
  linarith only [q,p.counted h,b,p.tiny,f,mu.1]

lemma physical : PhysicalCost.Terms w A τ w.p.nu τ τ τ :=
  ⟨velocity p h u (VelocityTest.dyadic _),velocity p h u (VelocityTest.star _),
    repeated p h u,fun _ m => interval p h u m⟩

end
end CoulombR12.Hierarchy
