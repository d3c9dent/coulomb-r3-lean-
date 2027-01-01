import CoulombR12.Hierarchy.Cycle

/-! The same choice controls the initial, exterior and measured test hypotheses. -/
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

include p
lemma limits (u : Link w A) (slow : Graph.inflation F.base A.ψ ≤ Initial.ud/4) :
    Initial.limits F w A := by
  refine ⟨initial p,?_,p.opened,?_⟩
  · change Graph.inflation F.base A.ψ + 3*Opening.rate < Initial.ud
    linarith only [slow,mu.2.2.1,Opening.rate_pos]
  linarith only [u.zeta,p.level,mu.1,mu.2.1]

include h u in
lemma late (len : a = A.Tbar) (tol : A.ε = cal.tol)
    (slow : Graph.inflation F.base A.ψ ≤ Initial.ud/4) : Budget.Late F w cal A w.p.nu := by
  have a₀ := p.first
  have q := p.fine
  have b := h.nu
  have y := p.small
  have x : w.p.a = w.p.lam/1000000 := w.p.a_eq
  have l := p.zeta
  have r := u.zeta
  have j := u.a
  have t := p.tiny
  have relaxed (s : Graph.inflation F.base A.ψ ≤ Initial.ud/4) : Graph.inflation F.base A.ψ ≤ 1 :=
    s.trans (by linarith [mu.2.2.2.2.2])
  refine ⟨⟨r,by linarith [w.p.hlam_pos],?_,by linarith [A.pp],
    by linarith [F.haT,F.hT],tol,by linarith,by linarith [h.gamma,A.pp],
    by linarith [A.pp],relaxed slow⟩,len,initial p,max_le w,by linarith,
    ⟨?_,slow⟩,(tests p u).2⟩
  · refine (max_le w).trans (le_min ?_ ?_)
    · linarith only [q,t,A.pp,u.kappa,mu.2.2.2.1,mu.1]
    linarith only [q,y,j,A.pp]
  linarith only [losses p,mu.2.1,mu.2.2.1,p.tiny,A.pp]

end
end CoulombR12.Hierarchy
