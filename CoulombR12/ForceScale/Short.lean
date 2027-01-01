import CoulombR12.ForceScale.Basic

/-! Any fixed multiple of R L sqrt h is at most h uniformly on the full range of radii. -/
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

theorem short (γ c : ℝ) (gp : γ < 1/20) (cp : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, R ≤ (n:ℝ)^(-(1/2:ℝ)+2*γ) →
      c * R * probeLog n * Real.sqrt (probeH n) ≤ probeH n := by
  filter_upwards [large,decay cp zero_lt_one (by linarith : 0 < 1/2-2*γ) 2] with n ⟨np,h⟩ d
  intro R high
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < probeLog n := by linarith
  obtain ⟨_,u,_,m,_⟩ := window (by linarith : 1 ≤ probeLog n)
  apply le_of_mul_le_mul_left _ lp
  refine le_trans ?_ m
  calc
    _ ≤ probeLog n * (c * (n:ℝ)^(-(1/2:ℝ)+2*γ) * probeLog n * 1) := by gcongr
    _ = c * probeLog n^2 / (n:ℝ)^(1/2-2*γ) := by
      rw [show -(1/2:ℝ)+2*γ = -(1/2-2*γ) by ring,Real.rpow_neg pn.le,div_eq_mul_inv]
      ring
    _ ≤ 1 := (div_le_iff₀ (Real.rpow_pos_of_pos pn _)).mpr d

end
end CoulombR12.ForceScale
