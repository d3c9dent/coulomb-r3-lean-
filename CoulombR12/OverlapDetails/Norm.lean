import CoulombR12.OverlapDetails.Joint

/-! The joint L² norms and the normalized convolution estimate by Cauchy–Schwarz. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OverlapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section2.Background
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (R p : ℝ) (M : Measure X) [IsFiniteMeasure M]

abbrev normTwo := (eLpNorm (smoothDensity F R p) 2 (M.prod volume)).toReal

theorem scale_eq :
    (fun a => smoothDensity F R p a * smoothDensity G R p a) =
      (fun a => amount F R p a * amount G R p a / (doubleVolume p)^2) := by
  funext a
  rw [smoothDensity,smoothDensity,sq,div_mul_div_comm]

theorem smooth_product (hp : 0 < p) :
    Integrable (fun a => smoothDensity F R p a * smoothDensity G R p a) (M.prod volume) := by
  rw [scale_eq]
  exact (product_integrable F G R p M hp).div_const _

theorem member (hp : 0 < p) : MemLp (smoothDensity F R p) 2 (M.prod volume) := by
  rw [memLp_two_iff_integrable_sq (smooth_m F R p).aestronglyMeasurable]
  simpa only [sq] using smooth_product F F R p M hp

theorem two (hp : 0 < p) :
    normTwo F R p M =
      Real.sqrt (∫ a, smoothDensity F R p a * smoothDensity F R p a ∂M.prod volume) := by
  rw [normTwo,(member F R p M hp).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,one_div]
  simp only [←Real.sqrt_eq_rpow,sq,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem schwarz (hp : 0 < p) :
    (∫ a, smoothDensity F R p a * smoothDensity G R p a ∂M.prod volume) ≤
      normTwo F R p M * normTwo G R p M := by
  rw [two F R p M hp,two G R p M hp]
  have nn (H : Family X) (a) : 0 ≤ smoothDensity H R p a :=
    div_nonneg (amount_nn ..) (positive p hp).le
  have h (H J : Family X) : 0 ≤
      ∫ a, smoothDensity H R p a * smoothDensity J R p a ∂M.prod volume :=
    integral_nonneg fun a => mul_nonneg (nn H a) (nn J a)
  apply CubeDetails.cs (h F F) (h G G) (h F G)
  intro l
  have f := smooth_product F F R p M hp
  have g := smooth_product G G R p M hp
  have a := smooth_product F G R p M hp
  rw [←integral_const_mul,←integral_const_mul,←integral_add (f.const_mul _) g]
  apply integral_mono (a.const_mul _) ((f.const_mul _).add g)
  intro y
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (l*smoothDensity F R p y - smoothDensity G R p y)]

end
end CoulombR12.OverlapDetails
