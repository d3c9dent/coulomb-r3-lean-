import CoulombR12.SpanPrices.Product
import CoulombR12.OccupiedCycle.Gain

/-! The actual occupied-cycle integral in Case 2, with both time orders and both choices of the large edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SpanPrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open UnmarkedTable (fixedP)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud)
variable {N M C K Q p q x y b μ δ α τ ι ψ L w H A S D E κ : ℝ}

open OccupiedCycle
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (orbits)
variable {V : Type} [Fintype V] [DecidableEq V] {a T R B η : ℝ}
  {F : FlowData a T} {n : ℕ} {Z : Set PhasePoint}
  {r v : V → ℝ} {G : Set (V → ℝ)} {e g : V}

/-- When h is on the cycle, apply both bounds to the very same unforced integral.
There is no independent choice of the shared comparison between the summands. -/
theorem on_cycle (c : Circuit V) (b : Budget F C R B η Z n)
    (h : Tests a T C D B n r v G) (eg : e ≠ g)
    (lo : ∀ t ∈ G, ∃ i j, i ≠ g ∧ j ≠ g ∧ D ≤ |t i-t j|)
    (n₁ : 1 ≤ (n:ℝ)) (tn : 0 ≤ τ) (an : 0 ≤ α)
    (low : (n:ℝ)^(-(1/3:ℝ)) ≤ q)
    (speed : v e = q+price n M τ) :
    ENNReal.ofReal ((n:ℝ)^(-M+δ) * (CycleBins.openFee n 1 1 ((n:ℝ)^(-4*α)) q (price n M τ) +
      CycleBins.heldFee 1 q (price n M τ))) *
        OccupiedCycle.integral c Z (orbits F (fun _ => 0)) C r v G ≤
    ENNReal.ofReal (common n δ α τ *
      (((n:ℝ)^(-M)+(n:ℝ)^(-(1/6:ℝ)-M/2))*|OccupiedCycle.cost C R D n η (Fintype.card V)| +
        |bonus C R D n η (Fintype.card V)| * Real.sqrt (v g))) := by
  have z := OccupiedCycle.cycle c b h (fun t ht => by
    obtain ⟨i,j,_,_,k⟩ := lo t ht
    exact ⟨i,j,k⟩)
  have y := OccupiedCycle.gain c b h eg lo
  rw [speed] at y
  rw [chb (zero_lt_one.trans_le n₁)]
  exact low_speed n₁ tn an low _ (abs_nonneg _) (abs_nonneg _)
    (z.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    (y.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))))

end
end CoulombR12.SpanPrices
