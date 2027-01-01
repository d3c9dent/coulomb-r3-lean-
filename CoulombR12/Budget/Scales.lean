import CoulombR12.Selection.Markov
import CoulombR3.Section3.PlainBudget

/-! A power allowance for all dyadic indices and the restored edges. -/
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

lemma dyadic (h : 1 ≤ Real.log n) : (levels n:ℝ) ≤ (1/Real.log 2+2) * Real.log n := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have q : 0 ≤ Real.logb 2 (n:ℝ) := by rw [Real.logb]; exact div_nonneg (by linarith) p.le
  have l := Nat.ceil_lt_add_one q
  unfold levels
  push_cast
  rw [Real.logb] at *
  rw [add_mul,one_div,inv_mul_eq_div]
  linarith

theorem scales (w : Coordinates.Range) (xp : 0 < x) :
    ∀ᶠ n : ℕ in atTop, (levels n:ℝ≥0∞)^(2*w.g) ≤ power n x := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := PinMoment.log_budget xp
    (show 0 ≤ (1/Real.log 2+2)^(2*w.g) by positivity) (2*w.g)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n q l
  rw [Real.rpow_zero,mul_one,←mul_pow] at q
  have e := (pow_le_pow_left₀ (Nat.cast_nonneg _) (dyadic (n:=n) l) (2*w.g)).trans q
  simpa only [power,ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal e

theorem bridge (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (vp : 0 < v) :
    ∀ᶠ n : ℕ in atTop, Volume.bridgeCost w B A n v ≤ power n (13*v) := by
  let K := TreeVolume.bridgeFee B.T A.Tbar (TreeVolume.spanR B w.β) A.A
  have h := PinMoment.log_budget (by linarith : 12*v < 13*v) (abs_nonneg K) 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n q
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)) (power_nn _ _)).trans q)

def extra (w : Coordinates.Range) (v : ℝ) (g : ℕ) := if g = 0 then 0 else 26*v*w.g

lemma bridges_le (a₀ : Ticket w g H) (nn : 1 ≤ (n:ℝ)) (vp : 0 < v)
    (h : Volume.bridgeCost w B A n v ≤ power n (13*v)) :
    Volume.bridgeCost w B A n v ^ bridges a₀.q ≤ power n (extra w v g) := by
  refine (pow_le_pow_left' h _).trans ?_
  rw [←power_times]
  apply power_le nn
  unfold extra
  split
  next e => simp [a₀.none e]
  have t : (bridges a₀.q:ℝ) ≤ 2*w.g := by exact_mod_cast a₀.bridges
  exact (mul_le_mul_of_nonneg_left t (show 0 ≤ 13*v by positivity)).trans_eq (by ring)

end
end CoulombR12.Budget
