import CoulombR12.Hierarchy.Items

/-! Margins shared by launch, mark and velocity tests at the two local scales. -/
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

lemma caps (u : Link w A) : 4*w.α < min A.κ (10*A.a) := by
  rw [u.a,u.kappa];exact p.spacing

lemma cost : RepeatTree.cost w ≤ μ₁/4 := by
  rw [RepeatTree.cost,w.p.a_eq]
  linarith only [p.extra,p.lam,p.tiny,mu.1]

lemma overhead_small : Interior.overhead A w.p.nu ≤ 1210*A.ψ := by
  unfold Interior.overhead Cuts.exponent
  linarith only [p.fine,A.pp]

lemma losses : Measured.loss A w.p.nu ≤ 310*A.ψ := by
  unfold Measured.loss Cuts.exponent
  linarith only [p.fine,A.pp]

lemma initial : Initial.fineMark A.ψ := by
  exact ⟨A.pp,by linarith only [p.tiny,A.pp,mu.2.1,mu.2.2.1]⟩

lemma tests (u : Link w A) : Seeds.Room w A ∧ Plain.Room w A := by
  have a := (lt_min_iff.mp (caps p u)).1
  rw [u.kappa] at a
  exact ⟨⟨by rwa [u.kappa],by rw [u.kappa];linarith⟩,
    ⟨by rw [u.kappa];linarith [p.plain,mu.1,mu.2.2.2.1],
     by rw [u.kappa];linarith [p.plain,mu.1,mu.2.2.2.1]⟩⟩

include h

lemma mark {δ : ℝ} (small : δ ≤ μ₁/2) (hi : μ₁ ≤ χ) :
    MarkCost.Margin w A w.p.nu τ τ δ χ := by
  unfold MarkCost.Margin
  have y : μ₁ ≤ Initial.ud := by linarith [mu.2.1,mu.2.2.1,mu.1]
  refine le_trans ?_ (le_min y hi)
  linarith only [overhead_small p,losses p,p.fine,h.nu,p.counted h,p.tiny,small,mu.1]

lemma velocity (u : Link w A) {ρ q : ℝ} (row : Row w.p ρ q) :
    VelocityCost.Terms w A τ w.p.nu τ τ ρ q := by
  have b := row.floor
  have l := row.low
  have j := p.small
  have d := p.first
  have s := p.fine
  have t := h.nu
  refine ⟨h.tp,by linarith,w.p.hnu_pos,by linarith,h.tp,by linarith,h.tp,row,
    by linarith [A.pp],by linarith [A.pp,h.gamma],caps p u,?_,?_⟩
  · unfold VelocityVolume.Margin
    linarith only [b,l,j,s,t,A.pp,p.counted h,p.extra,overhead_small p]
  exact mark p h (by linarith [p.extra,p.tiny,mu.1]) (by linarith [mu.2.2.2.2.1])

end
end CoulombR12.Hierarchy
