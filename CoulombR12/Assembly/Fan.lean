import CoulombR12.Returns.Selected
import CoulombR12.Assembly.Costs

/-! Choose the fan cutoff before every fine group, rank and graph-weight parameter. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Assembly
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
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
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}

open Integrals (Parameters lift_rep)
open Comparison (monitor_valid)

theorem uniform (F : FlowData a σ) (h : Admissible W F.toDensity) :
    ∃ M₀ : ℕ, ∀ (r₁ : Coordinates.Range) (u₀ : Graph.Settings), Initial.fineMark u₀.ψ →
      ∃ (S : Threshold W (Initial.law F.extended)) (c d D : ℝ) (m : ℕ)
        (G : ∀ n, Set (State n)), Parameters F S r₁ u₀ c d D m M₀ G := by
  obtain ⟨M₀,S,c,D₀,m₀,lay,tg,fan⟩ := Fan.proposition_fan F h
  refine ⟨M₀,?_⟩
  intro r₁ u₀ p
  obtain ⟨D₁,m₁,p₁,r⟩ := Comparison.uniform F (bulkKStar r₁.β)
  let d := min (Local.localTime F.M) (Fan.sepLag F / 2)
  have dp : 0 < d := lt_min (Local.localTime_pos F.pos) (half_pos (Fan.sepLag_pos F))
  have dl : 2*d ≤ Fan.sepLag F := by
    linarith [show d ≤ Fan.sepLag F / 2 from min_le_right _ _]
  let D := max D₀ D₁
  let m := max m₀ m₁
  have dn : 0 < D := lt_of_lt_of_le p₁ (le_max_right _ _)
  obtain ⟨G,a,b,w⟩ := fan u₀ r₁.C (2*d) D m p r₁.hC (by positivity) dl
    (le_max_left _ _) (le_max_left _ _)
  refine ⟨S,c,d,D,m,G,lay,dp,min_le_left _ _,dn,
    lift_rep r (le_max_right _ _) (le_max_right _ _),
    tg.more (le_max_left _ _) (le_max_left _ _),dl,
    monitor_valid F S lay.cp dn.le d m,a,b,?_⟩
  intro n y i
  have v := w n y i
  unfold Fan.monitors at v
  rw [show 2*d/2 = d by ring] at v
  exact v


end
end CoulombR12.Assembly
