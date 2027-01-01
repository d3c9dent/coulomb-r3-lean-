import CoulombR12.Budget.Margin
import CoulombR12.Budget.Sum

/-! The three expectation bounds and separation from the stopping thresholds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Budget
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages
open Coordinates.Range (Branch)
open TreeVolume (Ed bridges)
open FirstEquality (Ticket Tickets coefficient power power_le power_plus power_times
  power_zero power_one power_nn boundAt entryFee encode size_tree)
open CoulombR12.Tree (d₀)
open Ranks (saved)
open Selection (due count levels baseCost)
variable {n k b r i j g m M₀ : ℕ} {a σ D Z d M K ε N β v C Y x y : ℝ}
    {B : VlasovBackground} {w : Coordinates.Range} {A : Graph.Settings} {H : Full n}
    {F : FlowData a σ} {q : Branch H}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size

theorem Conditions.expected (h : Conditions w v r M₀) (s : g < w.g) :
    exponent w v (slack w) r M₀ g + slack w ≤ expect w r M₀ g := by
  have l : (g:ℝ) ≤ w.g := by exact_mod_cast s.le
  have p := mul_le_mul_of_nonneg_left l (show 0 ≤ w.ζ by linarith [w.hz,w.p.hlam_pos])
  have t := h.cost
  have m : slack w ≤ d₀/10 := min_le_right ..
  unfold exponent front extra saved expect
  by_cases a : g = 0
  · simp only [a,↓reduceIte,Nat.cast_zero,mul_zero,add_zero,neg_zero]
    linarith [show slack w ≤ w.δ/4 from min_le_left ..]
  simp only [a,↓reduceIte]
  split
  · linarith [Tree.pos]
  linarith [one]

theorem Conditions.separation (h : Conditions w v r M₀) (s : g < 5*w.K) :
    expect w r M₀ g + gain w r M₀ g ≤ rankThreshold w.K w.δ g := by
  unfold expect gain
  split
  next a =>
    rw [a,rankThreshold,ite_eq_left (Nat.zero_le _)]
    simp only [Nat.cast_zero,mul_zero,zero_div,sub_zero]
    linarith
  split
  next a => linarith [h.small a]
  linarith [FirstEquality.above_five w s]

theorem Conditions.bound (h : Conditions w v r M₀) (s : g < 5*w.K)
    (F : FlowData a σ) (A : Graph.Settings) (Z C : ℝ) (k b : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, sum F w A Z v C k b r M₀ g n ≤
      ENNReal.ofReal (J * (n:ℝ)^expect w r M₀ g) := by
  obtain ⟨D,p,t⟩ := total F w A Z C k b r M₀ g h.pos (slack_pos w)
  refine ⟨D,p,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with n a l
  exact a.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast l : (1:ℝ) ≤ n)
      (h.expected (FirstEquality.first_limit w s).1)) p.le))

end
end CoulombR12.Budget
