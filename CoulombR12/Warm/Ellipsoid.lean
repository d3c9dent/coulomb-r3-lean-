import CoulombR12.Warm.Smooth

/-! The warm ellipsoid on the revised time interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Warm
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (RatesOn MomentLimit PathLimit window)
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {f₀ : PhasePoint → ℝ} {x : R3}

open CoulombR3.Section4.Warm (Scales normalization datum Axial constant_pos formula no_axial)

/-- The anisotropic bump in the introduction, with an arbitrary choice
of velocity scales, on the explicit interval (C) of the new manuscript. -/
theorem ellipsoid {A D : Scales} (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i)
    (distinct : Injective A) :
    let f := (datum ha hd).p
    0 < normalization A D ∧ (∫ z, f z) = 1 ∧ ¬Axial f ∧
    (∀ x v : R3, let r := ∑ i, ((x i)^2/(A i)^2 + (v i)^2/(D i)^2)
      f (x,v) = if r < 1 then normalization A D * Real.exp (-1 / (1-r)) else 0) ∧
    0 < window f ∧
    ∃ P : Density (window f), ∃ Φ : ℝ → PhasePoint → PhasePoint,
    ∃ hΦ : Continuous (uncurry Φ), Main.Dynamics f P Φ ∧
      ∀ T : ℝ, 0 < T → T ≤ window f →
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f hΦ T k) := by
  refine ⟨constant_pos ha hd,?_,no_axial ha hd distinct,formula ha hd,
    all_intervals (ofInitial (datum ha hd))⟩
  change (∫ z, normalization A D * CoulombR3.Section4.Warm.bump A D z) = 1
  rw [integral_const_mul,normalization]
  exact inv_mul_cancel₀ (inv_pos.mp (constant_pos ha hd)).ne'

end
end CoulombR12.Warm
