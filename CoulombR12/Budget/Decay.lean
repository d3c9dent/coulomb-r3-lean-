import CoulombR12.Budget.Expected

/-! Uniform polynomial decay over the finitely many ranks, including ties. -/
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

open Stop (Decay)

def rankCost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C : ℝ) (k b r M₀ g n : ℕ) :=
  sum F w A Z v C k b r M₀ g n / ENNReal.ofReal (boundAt w n g / 2)

theorem Conditions.rank (h : Conditions w v r M₀) (s : g < 5*w.K)
    (F : FlowData a σ) (A : Graph.Settings) (Z C : ℝ) (k b : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, rankCost F w A Z v C k b r M₀ g n ≤
      ENNReal.ofReal (J * (n:ℝ)^(-gain w r M₀ g)) := by
  obtain ⟨J,p,l⟩ := h.bound s F A Z C k b
  refine ⟨2*J,by positivity,?_⟩
  filter_upwards [l,eventually_ge_atTop 1] with n u j
  exact (ENNReal.div_le_div_right u _).trans
    (FirstEquality.quotient_le p.le (by exact_mod_cast j : (1:ℝ) ≤ n) (h.separation s))

def allRanks (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C : ℝ) (k b r M₀ n : ℕ) :=
  ∑ g ∈ Finset.range (5*w.K), rankCost F w A Z v C k b r M₀ g n

theorem Conditions.decay (h : Conditions w v r M₀) (F : FlowData a σ) (A : Graph.Settings)
    (Z C : ℝ) (k b : ℕ) : Decay (allRanks F w A Z v C k b r M₀) := by
  let I := Finset.range (5*w.K)
  choose! J pos bill using fun g (l : g ∈ (I : Set ℕ)) =>
    h.rank (Finset.mem_range.mp l) F A Z C k b
  refine ⟨∑ g ∈ I, J g,margin w, Finset.sum_nonneg fun g u => (pos g u).le,margin_pos w,?_⟩
  filter_upwards [(Filter.eventually_all_finite I.finite_toSet).mpr bill,
    eventually_ge_atTop 1] with n q z
  have j : (1:ℝ) ≤ n := by exact_mod_cast z
  have p := zero_lt_one.trans_le j
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i m =>
    mul_nonneg (pos i m).le (Real.rpow_nonneg p.le _))]
  refine Finset.sum_le_sum fun i m => ?_
  exact (q i m).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le j (neg_le_neg (gain_le ..))) (pos i m).le))

end
end CoulombR12.Budget
