import CoulombR12.Volume.Ordinary

/-! The block law, tested on any nonnegative measurable function, uses a unit time atom and the exact speed normalization. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MarkMeasures
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Orbit Passages
open Passages.Angles (Calibration)
open Coordinates.Range (Branch)
open TreeVolume (Ed lost)
open Volume
variable {n : ℕ} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {H : Full n}
    {F₀ : Set (Sym2 (Fin n))} {q : Branch H} {η : ℝ} {L : Shell q} {j : Ed q}

def box (R : ℝ) := {z : PhasePoint | across R z}

theorem box_meas (R : ℝ) : MeasurableSet (box R) :=
  (measurableSet_le measurable_fst.norm measurable_const).inter
    (measurableSet_le measurable_snd.norm measurable_const)

theorem block_price {N Q : ℝ} (h : 0 < N) :
    N * flat B A N Q = N^(1+Graph.inflation B A.ψ)/Q := by
  rw [flat,Real.rpow_add h,Real.rpow_one,mul_div_assoc]

theorem block (hn : 0 < (n:ℝ)) (p : paired q j)
    (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (η : ℝ)
    (L : Shell q) (F₀ : Set (Sym2 (Fin n))) {f : RoughPin → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ z, f z ∂laws w cal A η L F₀ j) =
      ENNReal.ofReal ((n:ℝ)^(1+Graph.inflation B A.ψ)/L.speed j) *
        ∫⁻ z in box (radius w cal (L.speed j)), f (0,z) := by
  have eq : tariff w cal A η L F₀ j = packed w cal A n (L.speed j) := by
    funext y
    simp only [tariff,p,↓reduceIte]
  simp only [laws,law,clock,eq,p,↓reduceIte]
  have v := packed_meas w cal A n (L.speed j)
  rw [lintegral_withDensity_eq_lintegral_mul _ v m,
    lintegral_prod _ (v.mul m).aemeasurable,lintegral_dirac,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator (box_meas _)]
  apply lintegral_congr
  intro z
  unfold packed
  rw [block_price hn]
  by_cases h : across (radius w cal (L.speed j)) z
  · rw [Set.indicator_of_mem (show z ∈ box _ from h)]
    simp [h]
  rw [Set.indicator_of_notMem (show z ∉ box _ from h)]
  simp [h]

end
end CoulombR12.MarkMeasures
