import CoulombR12.Exponents.Fine

/-! Two choices of the bridge exponent in Proposition p:seedprob. -/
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

/-- The same coefficient and charge budget work for every bridge loss
between b₊ and 2λ. In particular a prescribed omission can use its own
loss without changing the underlying observation. -/
theorem limits (p : Coarse w ψ r M₀) : Scales.maximum w ≤ 2*w.p.lam := by
  have a : w.p.a = w.p.lam/1000000 := w.p.a_eq
  exact (Hierarchy.max_le w).trans (by linarith only [p.fine,p.small,a,w.p.hlam_pos])

theorem varying (p : Coarse w ψ r M₀) (t : Budget.Late F w cal A v)
    {d' : ℝ} (lo : Scales.maximum w ≤ d') (hi : d' ≤ 2*w.p.lam) :
    Budget.Late F w cal A d' ∧ Seeds.affordable w d' := by
  have tiny : 10000*A.ψ ≤ Initial.ud/4 := by
    have q := t.tight.inflation
    unfold Graph.inflation at q
    have u := mul_nonneg (Nat.cast_nonneg (count F.base.T (cell F.base.T F.base.L0)) (α:=ℝ)) A.pp.le
    linarith only [u,q]
  have c : d' ≤ 1/18 := by
    linarith only [hi,p.lam,mu.2.2.2.2.1]
  have loss : Measured.loss A d' ≤ Initial.ud/4 := by
    unfold Measured.loss Cuts.exponent
    linarith only [tiny,p.lam,hi,mu.2.1,mu.2.2.1,A.pp]
  refine ⟨⟨t.reg,t.len,t.mark,lo,c,⟨loss,t.tight.inflation⟩,t.room⟩,?_⟩
  unfold Seeds.affordable
  have h : (w.α+w.ζ+24*d')*w.g ≤ 2*((w.g:ℝ)*(w.ζ+24*w.p.lam+w.α)) := by
    rw [← mul_assoc 2, mul_comm 2, mul_assoc, mul_comm (w.α+w.ζ+24*d')]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hi,w.ha,w.hz,w.p.hlam_pos]
  linarith only [h,p.count,CoulombR12.Tree.pos]

end
end CoulombR12.CommonStop
