import CoulombR12.MarkMeasures.Block

/-! Exact shell factor for a separate mark, including the case of a restored bridge. -/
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

theorem separate_price (cal : Calibration B) (A : Graph.Settings) (N h : ℝ) :
    separateFactor cal A N h =
      (2*A.A/cal.lower)*Real.log N*N^(Graph.inflation B A.ψ)/h := by
  unfold separateFactor
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem separate (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (tag : tagged F₀ q j) (out : ¬ paired q j) :
    laws w cal A η L F₀ j =
      ENNReal.ofReal ((2*A.A/cal.lower)*Real.log n*(n:ℝ)^(Graph.inflation B A.ψ)/L.height j) •
        ((volume : Measure RoughPin).withDensity
          (if lost q j then bridgePin w B A n η else basicPin w B A n)) := by
  rw [price_eq w cal A η L F₀ j out,ite_eq_left tag,separate_price]
  rfl

theorem separate_integral (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (η : ℝ) (L : Shell q) (tag : tagged F₀ q j) (out : ¬ paired q j) (f : RoughPin → ℝ≥0∞) :
    (∫⁻ z, f z ∂laws w cal A η L F₀ j) =
      ENNReal.ofReal ((2*A.A/cal.lower)*Real.log n*(n:ℝ)^(Graph.inflation B A.ψ)/L.height j) *
        ∫⁻ z, f z ∂ordinaryLaw w B A η q j := by
  rw [price_eq w cal A η L F₀ j out,ite_eq_left tag,separate_price,lintegral_smul_measure]
  rfl

end
end CoulombR12.MarkMeasures
