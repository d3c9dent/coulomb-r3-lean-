import CoulombR12.ForceScale.Basic

/-! Absorb the cardinality overhead for the exact exceptional set. The factor is logarithmic to the fifth power. -/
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

theorem count (β γ C : ℝ) (gp : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, (n:ℝ)^(-(1/2:ℝ)+γ) ≤ R →
      (2*(bulkK0 β:ℝ)+1) + (bulkK0 β:ℝ)*Real.exp (2*C)*probeLog n^5 ≤ n*R^2*probeH n := by
  let X := 2*(bulkK0 β:ℝ)+1
  let Y := (bulkK0 β:ℝ)*Real.exp (2*C)
  have xp : 0 ≤ X := by unfold X; positivity
  have yp : 0 ≤ Y := by unfold Y; positivity
  filter_upwards [large, decay (add_nonneg xp yp) zero_lt_one (by positivity : 0 < 2*γ) 6]
    with n ⟨np,h⟩ d
  intro R low
  rw [one_mul] at d
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < probeLog n := by linarith
  have hp := probeH_pos (show 1 < n by omega)
  have pow : (n:ℝ) * ((n:ℝ)^(-(1/2:ℝ)+γ))^2 = (n:ℝ)^(2*γ) := by
    rw [← Real.rpow_natCast ((n:ℝ)^(-(1/2:ℝ)+γ)) 2,←Real.rpow_mul pn.le,
      ←Real.rpow_one_add' pn.le (by push_cast; linarith)]
    congr 1
    push_cast
    ring
  have one : 1 ≤ probeLog n := by linarith
  have h₁ := (window one).2.2.2.1
  calc
    _ ≤ (X+Y)*probeLog n^5 := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right xp (one_le_pow₀ one)) le_rfl
    _ ≤ (X+Y)*probeLog n^5*(probeLog n*probeH n) :=
      le_mul_of_one_le_right (by positivity) h₁
    _ = (X+Y)*probeLog n^6*probeH n := by ring
    _ ≤ (n:ℝ)^(2*γ)*probeH n := by gcongr
    _ ≤ _ := by rw [←pow]; gcongr

end
end CoulombR12.ForceScale
