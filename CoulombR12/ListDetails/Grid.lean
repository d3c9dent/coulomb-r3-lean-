import CoulombR12.PaperPowers.Order
import CoulombR12.ForestRules.Table

/-! Literal bounds for the parameter list and the ceiling used by the small-tree estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ListDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section2 SimpleGraph Sync Reduction PaperPowers Scales
attribute [local irreducible] firstRank Sync.size Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.fine Scales.levels
variable {J₀ i j k : ℕ} {ψ ε τ e b η γ d₂ : ℝ} {w : Coordinates.Range}
set_option synthInstance.maxSize 8192

theorem ceiling {g k : ℕ} (p : 0 < η) :
    Reduction.lim g k η = ⌈((g:ℝ)+4)*((k:ℝ)+2)+100/η⌉₊ := by
  unfold Reduction.lim
  rw [Nat.add_comm, ← Nat.ceil_add_natCast (by positivity : 0 ≤ 100/η)]
  push_cast
  rw [add_comm]

theorem cutoff (h : Earlier w J₀ ψ e) :
    w.α < 10^(-7:ℤ)*((w.g:ℝ)+1)^(-4:ℤ) ∧ w.p.deltaStar < w.p.a/100 := by
  have a := h.alpha.small
  have b := h.weight.small
  norm_num at b
  have q : w.p.deltaStar < w.p.a/10^5 := by
    rw [← h.delta]
    exact h.small.trans_le (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))
  constructor
  · rw [zpow_neg,zpow_neg,← div_eq_mul_inv]
    apply (lt_div_iff₀ (by positivity)).mpr
    norm_num
    linarith only [a,b]
  · have z := w.p.a_pos
    linarith

theorem grid (h : Earlier w J₀ ψ e)
    (v : Later w b τ η ε γ d₂ e) :
    0 < η ∧ η < 1/100 ∧ w.J = 4*w.g+10 ∧
    w.α < 10^(-7:ℤ)*((w.g:ℝ)+1)^(-4:ℤ) ∧ w.p.deltaStar < w.p.a/100 ∧
    Reduction.lim w.g k η = ⌈((w.g:ℝ)+4)*((k:ℝ)+2)+100/η⌉₊ := by
  have m := v.bound
  have f := (at_most w (w.g+1)).trans (unit w)
  have s := min_le_right b (levels w (w.g+1))
  norm_num at m
  exact ⟨v.hp, by linarith [v.small], rfl, (cutoff h).1, (cutoff h).2, ceiling v.hp⟩

end
end CoulombR12.ListDetails
