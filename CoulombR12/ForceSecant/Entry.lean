import CoulombR12.ForceSecant.Single

/-! Price the singular integral only where the indicator in the shift is nonzero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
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

def price (B : VlasovBackground) (β : ℝ) (n : ℕ) :=
  prefactor B β * Real.sqrt (probeLog n) * probeLog n * (n:ℝ)^(-(1+β)/2)

def charge (B : VlasovBackground) (β C : ℝ) (n : ℕ) :=
  price B β n * ((bulkK0 β:ℝ) * (Real.exp (2*C)*probeLog n))

theorem positive (h : 0 < delta B β W n) : (n:ℝ)^β < W := by
  by_contra e
  rw [delta,ite_eq_right e] at h
  exact lt_irrefl _ h

theorem entry (np : 1 < n) (a1 : A ≤ 1) (wn : 0 ≤ w) (wp : (n:ℝ)^β < W)
    (db : D ≤ A*probeLog n*w) :
    delta B β W n * D ≤ price B β n * (w*W) := by
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp := probeLog_pos np
  have pn := prefactor_nn B β
  have d := delta_nn B β W n
  have h := db.trans (show A*probeLog n*w ≤ probeLog n*w from
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left lp.le a1) wn)
  refine (mul_le_mul_of_nonneg_left h d).trans ?_
  rw [delta,ite_eq_left wp, mul_div_assoc, Real.sqrt_mul lp.le]
  change prefactor B β * (Real.sqrt (probeLog n) * Real.sqrt (W/n)) * _ ≤ _
  calc
    _ ≤ prefactor B β * (Real.sqrt (probeLog n) * (W*(n:ℝ)^(-(1+β)/2))) * (probeLog n*w) := by
      gcongr
      exact sqrt_div_le_of_rpow_lt nn wp
    _ = _ := by unfold price; ring

end
end CoulombR12.ForceSecant
