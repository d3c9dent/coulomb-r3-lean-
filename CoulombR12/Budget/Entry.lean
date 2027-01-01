import CoulombR12.Budget.Rate

/-! The two alternatives in the cap have the same normalization. -/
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

lemma normalize (np : 0 < (n:ℝ)) (l : ℕ) (x y z u : ℝ)
    (T : ℝ≥0∞) (fin : T ≠ ⊤) :
    (T * ENNReal.ofReal (n:ℝ)⁻¹)^l * power n x *
      min (power n y) (power n z * ENNReal.ofReal u) =
    ENNReal.ofReal ((T.toReal/n)^l * min ((n:ℝ)^(x+y)) ((n:ℝ)^(x+z) * u)) := by
  have p : 0 ≤ T.toReal/n := by positivity
  rw [ENNReal.ofReal_mul (pow_nonneg p _),ENNReal.ofReal_pow p,div_eq_mul_inv,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal fin,
    ENNReal.ofReal_min,ENNReal.ofReal_mul (power_nn _ _),mul_assoc]
  change _ = _ * min (power n (x+y)) (power n (x+z)*_)
  rw [power_plus np,power_plus np,mul_assoc (power n x),mul_min]

end
end CoulombR12.Budget
