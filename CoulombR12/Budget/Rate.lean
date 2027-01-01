import CoulombR12.Budget.Scales

/-! A finite per-vertex constant for the counting rule. -/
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

def unit (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z C : ℝ) (k b : ℕ) : ℝ≥0∞ :=
  8 * (40^(w.g+1)) * (Volume.cap F.base * (1+Volume.price w F.base Z k b)) * Ranks.top F w A C

lemma unit_pos : 0 < unit F w A Z C k b := by
  have s := zero_lt_one.trans_le (Volume.cap_nn F.base)
  have t := zero_lt_one.trans_le (Ranks.top_one F w A C)
  unfold unit
  positivity

lemma unit_fin : unit F w A Z C k b ≠ ⊤ := by
  have s := Volume.cap_fin F.base
  have t := Ranks.top_fin F w A C
  unfold unit Volume.price TreeVolume.cubeFee
  finiteness

lemma unit_real : 0 < (unit F w A Z C k b).toReal := ENNReal.toReal_pos unit_pos.ne' unit_fin

def front (w : Coordinates.Range) (v x : ℝ) (g : ℕ) := 1+w.ζ*g+extra w v g+x

lemma initial (a₀ : Ticket w g H) :
    Volume.cap F.base ^ Fintype.card H.verts * Volume.price w F.base Z k b ≤
    (Volume.cap F.base * (1+Volume.price w F.base Z k b)) ^ Fintype.card H.verts := by
  rw [mul_pow]
  exact mul_le_mul_right ((le_add_self).trans (le_self_pow₀ le_self_add a₀.order_pos.ne')) _

lemma edge (a₀ : Ticket w g H) :
    (40:ℝ≥0∞)^H.edgeSet.ncard ≤ ((40:ℝ≥0∞)^(w.g+1))^Fintype.card H.verts := by
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) a₀.sparsity

end
end CoulombR12.Budget
