import CoulombR12.ForceScale.Basic

/-! Exact three-halves and five-halves logarithmic powers and a little-o estimate uniform in every rounded radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}
open ForceSecant

def factor (B : VlasovBackground) (β C : ℝ) :=
  prefactor B β * ((bulkK0 β:ℝ) * Real.exp (2*C))

theorem powers (B : VlasovBackground) (β C : ℝ) (lp : 0 < probeLog n) :
    price B β n = prefactor B β * probeLog n ^ (3/2:ℝ) * (n:ℝ)^(-(1+β)/2) ∧
    charge B β C n = factor B β C * probeLog n ^ (5/2:ℝ) * (n:ℝ)^(-(1+β)/2) := by
  have e : probeLog n ^ (3/2:ℝ) = Real.sqrt (probeLog n) * probeLog n := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add lp,Real.rpow_one]
  have d : probeLog n ^ (5/2:ℝ) = probeLog n ^ (3/2:ℝ) * probeLog n := by
    rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.rpow_add lp,Real.rpow_one]
  constructor
  · rw [e,price]; ring
  · rw [d,e,charge,price,factor]; ring

theorem negligible (B : VlasovBackground) (β C γ : ℝ)
    (bp : 0 < β) (gp : 0 < γ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R →
      charge B β C n ≤ ε * (R * probeLog n * Real.sqrt (probeH n)) := by
  have fp : 0 ≤ factor B β C := mul_nonneg (prefactor_nn _ _) (by positivity)
  filter_upwards [large, decay fp ep (by linarith : 0 < γ+β/2) 3] with n ⟨np,h⟩ d
  intro R low
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have rp := (Real.rpow_pos_of_pos pn _).trans_le low
  have l : 1 ≤ probeLog n := by linarith
  have lp : 0 < probeLog n := by linarith
  have L : probeLog n ^ (5/2:ℝ) ≤ probeLog n ^ 3 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le l (by norm_num)
  have m := (window l).2.2.2.2
  rw [(powers B β C lp).2]
  calc
    _ ≤ ε * (n:ℝ)^(γ+β/2) * (n:ℝ)^(-(1+β)/2) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left L fp).trans d) (by positivity)
    _ = ε * (n:ℝ)^(-(1/2:ℝ)+γ) := by
      rw [mul_assoc,←Real.rpow_add pn]
      congr 2
      ring
    _ ≤ ε * R := by gcongr
    _ ≤ _ := by
      rw [mul_assoc R]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right rp.le m) ep.le

end
end CoulombR12.ForceScale
