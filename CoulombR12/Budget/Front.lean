import CoulombR12.Budget.Rate

/-! The label factor is one copy of N, also for the singleton tree. -/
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

theorem front_cost (a₀ : Ticket w g H) (nn : 1 ≤ (n:ℝ)) (vp : 0 < v)
    (h : Volume.bridgeCost w F.base A n v ≤ power n (13*v))
    (l : (levels n:ℝ≥0∞)^(2*w.g) ≤ power n x) :
    (Selection.count w a₀.q:ℝ≥0∞) * ENNReal.ofReal (coefficient w H g) *
      Ranks.total F w A Z v C k b a₀.q ≤
    (unit F w A Z C k b * ENNReal.ofReal (n:ℝ)⁻¹)^Fintype.card H.verts *
      power n (front w v x g) := by
  have np : 0 < (n:ℝ) := by linarith
  have t := (size_tree a₀.tree).1
  rw [←Set.fintypeCard_eq_ncard] at t
  have s : (8:ℝ≥0∞)^Fintype.card (Ed a₀.q) ≤ (8:ℝ≥0∞)^Fintype.card H.verts :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Selection.count,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    coefficient,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,Ranks.total,Restriction.factor,TreeVolume.expense,t]
  refine (mul_le_mul' (mul_le_mul' (mul_le_mul' s l) (mul_le_mul' (edge a₀) le_rfl))
    (mul_le_mul' (mul_le_mul' (initial a₀) (mul_le_mul' le_rfl (bridges_le a₀ nn vp h)))
      le_rfl)).trans ?_
  rw [FirstEquality.spend_one np _ _ t,front,power_plus np,power_plus np,power_plus np]
  unfold unit power
  simp only [mul_pow]
  exact le_of_eq (by ring)

end
end CoulombR12.Budget
