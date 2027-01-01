import CoulombR12.Assembly.Run
import CoulombR3.Section4.RatesRanks

/-! Common numerical budgets for all five stopping estimates and an exhaustive finite level list. -/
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

/-- Numerical choices made before the coefficient A₀ and the graph constants. -/
structure Coarse (w : Coordinates.Range) (ψ : ℝ) (r M₀ : ℕ) : Prop where
  threshold : 10^4*(Ranks.limit r M₀:ℝ)/d₀ < w.K
  plain : 4/(w.K:ℝ) < α₀/4
  opened : 2 ≤ Opening.rate*w.K
  rank : FirstEquality.Gaps w
  delta : w.δ' ≤ w.p.deltaStar
  size : w.α < 1/10^7*((w.g:ℝ)+1)^(-4:ℤ)
  count : (w.g:ℝ)*(w.ζ+24*w.p.lam+w.α) < d₀/100
  stars : w.p.lamStar = 100*w.p.lam
  zeta : w.ζ = 10*w.p.lam
  lam : w.p.lam ≤ μ₁/10^8
  small : 10^6*ψ ≤ w.p.a
  alpha : 10^4*w.α ≤ ψ
  extra : Binned.extra w ≤ ψ
  fine : w.p.nu < ψ/10^9
  fineCount : w.p.nu*w.g ≤ ψ/100

/-- The last level and the smallest row are both fixed before τ. -/
structure Fine (w : Coordinates.Range) (τ ε : ℝ) : Prop where
  tp : 0 < τ
  level : τ < levels w (w.g+1)/10^8
  rows : ∀ i ≤ w.g, ∀ j < w.J, 100*τ ≤ Scales.hi w i j
  gamma : w.γ < τ/2
  slack : ε < τ

/-- Finite list of every level, including the final test level. -/
def list (w : Coordinates.Range) := (Finset.range (w.g+2)).image (levels w)

lemma listed (w : Coordinates.Range) : IntervalEvent.Listed w (list w) :=
  fun i hi => Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

lemma lower (h : Fine w τ ε) {i : ℕ} (l : i ≤ w.g+1) :
    τ < levels w i/10^8 := h.level.trans_le
  (div_le_div_of_nonneg_right ((Scales.mono w).antitone l) (by norm_num))

lemma upper (w : Coordinates.Range) (i : ℕ) : levels w i ≤ w.p.nu :=
  ((Scales.mono w).antitone (Nat.zero_le _)).trans_eq (Scales.start _)

lemma slots (h : Fine w τ ε) : Dates.Slots w (list w) τ := by
  refine ⟨?_,fun i hi => listed w i (hi.trans (Nat.le_succ _)),
    Scales.slots w h.tp (by linarith [h.level,Scales.pos w (w.g+1)])⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Scales.pos ..

end
end CoulombR12.Hierarchy
