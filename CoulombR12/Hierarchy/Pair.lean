import CoulombR12.Hierarchy.Physical

/-! All listed marked levels and all launch rows fit the common three exponents. -/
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

lemma marked : MarkedCost.Terms w A (list w) τ w.p.nu τ τ := by
  have a := p.fine
  have b := h.nu
  have d := h.tp
  refine ⟨d.le,w.p.hnu_pos.le,d,by linarith [A.pp],caps p u,d,by linarith [p.first],
    by linarith [A.pp],by linarith [p.counted h,A.pp],?_,?_⟩
  · linarith only [lower h (Nat.le_succ w.g),d]
  intro x m
  obtain ⟨i,q,rfl⟩ := Finset.mem_image.mp m
  have l := lower h (show i ≤ w.g+1 from Nat.le_of_lt_succ (Finset.mem_range.mp q))
  exact ⟨Scales.pos ..,by linarith only [upper w i,a,A.pp],by linarith⟩

lemma pair : PairCost.Terms w A (list w) τ w.p.nu τ τ τ := by
  have t := h.tp
  have j := h.nu
  have s := p.tiny
  have a := p.fine
  have b := p.first
  have r : PairStage.debt w A ≤ 2*A.ψ := by
    rw [PairStage.debt];linarith [p.extra,A.pp]
  refine ⟨?_,?_,marked p h u,mark p h (by linarith [mu.1]) le_rfl,
    t,w.p.hnu_pos,by linarith [mu.1],by linarith [h.gamma],le_rfl⟩
  · exact ⟨by unfold Cuts.exponent;linarith [A.pp],p.fresh,
      by linarith only [p.counted h,j,a,r,s,mu.1],w.p.hnu_pos.le,p.level⟩
  exact ⟨t,le_rfl,caps p u,le_rfl,by unfold PeakTree.gap; linarith [A.pp],
    by unfold PeakTree.gap; linarith⟩

lemma launch (steps : 300 ≤ k) : LaunchCost.Terms w A τ w.p.nu τ k := by
  have a := p.first
  have b := p.fine
  have j := h.nu
  have m := mu.2.2.2.2.1
  refine ⟨by linarith,by linarith,w.p.hnu_pos,?_,?_,caps p u,
    steps,h.tp,by linarith,?_⟩
  · unfold Unforced.gain
    linarith only [a,p.counted h]
  · change Flight.floors+Binned.extra w ≤ _
    unfold Flight.floors
    linarith only [mu.2.2.2.1,m,p.extra,a]
  unfold Flight.little Flight.gap
  linarith only [p.level,m]

end
end CoulombR12.Hierarchy
