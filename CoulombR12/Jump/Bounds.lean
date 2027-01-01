import CoulombR12.Jump.Monomials

/-! Universal constants for the pulse approximation at the physical scales. The margin includes the return to time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
variable {T R s t A C L D a c q M : ℝ} {P : Density T}

variable {t₀ h δ : ℝ}

theorem elementary (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C)
    (b : h ≤ t₀) :
    entry P C h ≤ entry P C 1 * t₀ ∧
    error P C h (C*t₀) ≤ error P C 1 C * t₀ := by
  have m : 0 ≤ factor P := (Real.exp_pos _).le
  have j : 0 ≤ T - 0 + 2 := by linarith
  have l : entry P C h ≤ entry P C 1*t₀ := by
    refine le_trans (b:=entry P C t₀) ?_ ?_
    · unfold entry
      gcongr
    exact le_of_eq (by unfold entry; ring)
  refine ⟨l,?_⟩
  unfold error
  refine le_trans (b:=(entry P C 1*t₀+C*t₀+C*t₀*(T-0+2))*factor P+C*t₀) ?_ ?_
  · gcongr
  exact le_of_eq (by ring)

theorem short_errors (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (_dn : 0 ≤ D)
    (b : h ≤ t₀) (u : t₀ ≤ δ^3) (v : t₀ ≤ δ^6) :
    entry P C h + C*t₀ + D*δ^3 + C*t₀ + D*δ^3 ≤
      (entry P C 1 + C + D + C + D)*δ^3 ∧
    dropped P C h (C*t₀) δ + C*t₀ ≤ (error P C 1 C+growth P+C)*δ^6 ∧
    error P C h (C*t₀) + C*t₀ ≤ (error P C 1 C+C)*t₀ ∧
    margin P C h (C*t₀) δ ≤ (error P C 1 C+growth P+C)*growth P*δ^6 := by
  obtain ⟨i,j⟩ := elementary P tn cn b
  have y := entry_nn P tn cn zero_le_one
  have z := error_nn P tn cn zero_le_one cn
  have m := (growth_pos P).le
  have l := i.trans (mul_le_mul_of_nonneg_left u y)
  have k := j.trans (mul_le_mul_of_nonneg_left v z)
  have a := mul_le_mul_of_nonneg_left u cn
  have r := mul_le_mul_of_nonneg_left v cn
  refine ⟨?_,?_,?_,?_⟩
  · simp only [add_mul]; linarith
  · unfold dropped; linarith
  · linarith
  unfold margin dropped
  rw [mul_right_comm _ (growth P) (δ^6)]
  exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left (b.trans v) cn]) m


end
end CoulombR12.Jump
