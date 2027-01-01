import CoulombR3.Section2.LocalTests
import CoulombR12.Fan.Scales

/-! On positive times the extended mass is exactly the original cubic distance integral without the initial contribution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

variable {k : ℕ} {P : GroupSystem k} {E : Set ℝ}

theorem physical (f : LocalEdge P) (b : ℝ) (h0 : P.t₀ = 0) (me : MeasurableSet E) :
    (f.dStar b).real (E ∩ Ioi 0) = P.D_int f.left f.right (E ∩ Ioc 0 P.t₁) := by
  have sep (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r f.left f.right t :=
    P.hsep _ _ f.property.2.1 f.property.2.2 t (by simpa only [h0] using ht)
  have hr : ContinuousOn (P.r f.left f.right) (Icc 0 P.t₁) := by
    exact ((P.hx_cont f.left).sub (P.hx_cont f.right)).norm.mono (by rw [h0])
  have hf : ContinuousOn (fun t => (P.N * P.r f.left f.right t ^ 3)⁻¹) (Icc 0 P.t₁) :=
    (continuousOn_const.mul (hr.pow 3)).inv₀ fun t ht => (mul_pos P.hN (pow_pos (sep t ht) 3)).ne'
  have empty (d : ℝ) : E ∩ Ioi 0 ∩ Icc d 0 = ∅ := by
    ext t
    exact iff_of_false (fun z => z.1.2.not_ge z.2.2) (notMem_empty _)
  have same : E ∩ Ioi 0 ∩ Ioc 0 P.t₁ = E ∩ Ioc 0 P.t₁ := by
    ext t
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.1⟩,z.2⟩⟩
  rw [LocalEdge.dStar,GroupSystem.pulseDStarMeasure,
    pulseTimeMeasure_real_apply (me.inter measurableSet_Ioi)
      (fun t ht => by positivity [P.hN,sep t ht]) hf,empty,measureReal_empty,mul_zero,
    zero_add,same]
  simp only [GroupSystem.D_int,mul_inv,integral_const_mul]

end
end CoulombR12.ExactScales
