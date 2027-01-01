import CoulombR12.SingularMoment.Tagged
import CoulombR12.Classical.Window

/-! The one-dimensional divergence at a tagged position, with the physical scale factor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section4.InitialWindow (rho outsideBall surface_mass unit_norm)
open CoulombR3.Section2.Particles CoulombR3.Section2.Background Picard
open CoulombR12.Window
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
variable {n : ℕ} {T t r ε : ℝ} {I : Datum} {P : Density T}

/-- The radial integral in the second moment computation is an extended
integral. Values at the origin play no role. -/
theorem radial (hp : 0 < n) (ep : 0 < ε) :
    ENNReal.ofReal (1/(n:ℝ)^2) *
      (∫⁻ r : ℝ in Ioo 0 ε, ENNReal.ofReal ((r^(-4:ℤ))*r^2)) = ⊤ := by
  have z : 0 < (n:ℝ) := by exact_mod_cast hp
  have a : (∫⁻ r : ℝ in Ioo 0 ε, ENNReal.ofReal ((r^(-4:ℤ))*r^2)) = ⊤ := by
    by_contra ne
    have h : IntegrableOn (fun r : ℝ => r^(-4:ℤ)*r^2) (Ioo 0 ε) := by
      have m : Measurable (fun r : ℝ => r^(-4:ℤ)*r^2) := by fun_prop
      refine ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal ?_).mpr (lt_top_iff_ne_top.mpr ne)⟩
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=ε))] with r hr
      have := hr.1
      change (0:ℝ) ≤ r^(-4:ℤ)*r^2
      positivity
    have eq : EqOn (fun r : ℝ => r^(-4:ℤ)*r^2) (fun r => r^(-2:ℝ)) (Ioo 0 ε) := by
      intro r hr
      change r^(-4:ℤ)*r^2 = r^(-2:ℝ)
      rw [Real.rpow_neg hr.1.le]
      norm_num [zpow_neg]
      have := hr.1
      field_simp
    have u := (intervalIntegral.integrableOn_Ioo_rpow_iff ep).mp
      ((integrableOn_congr_fun eq measurableSet_Ioo).mp h)
    norm_num at u
  rw [a,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

end
end CoulombR12.WindowDetails
