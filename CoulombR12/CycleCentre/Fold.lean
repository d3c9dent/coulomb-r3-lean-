import CoulombR12.CycleSparse.Source

/-! Disintegrate a weighted absolute-phase change, retaining all measured pins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCentre
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open Interior (size size_center)
open Projection (Hull)
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {R S : Set (PhasePoint × (PhasePoint × Y))} {u : Set (PhasePoint × Y)}
    {f : PhasePoint × Y → ℝ≥0∞} {g : PhasePoint × (PhasePoint × Y) → ℝ≥0∞}
    {D C r : ℝ≥0∞} {t : ℝ} {p z : PhasePoint} {y : Y}

def weigh (R : Set (PhasePoint × (PhasePoint × Y))) (f : PhasePoint × Y → ℝ≥0∞) :=
  R.indicator (fun x => f (x.1,x.2.2))

lemma weigh_m (m : MeasurableSet R) (mf : Measurable f) : Measurable (weigh R f) :=
  (mf.comp (measurable_fst.prodMk measurable_snd.snd)).indicator m

def area (S : Set (PhasePoint × (PhasePoint × Y))) :=
  fun x : PhasePoint × Y => volume {z | (x.1,z,x.2) ∈ S}

lemma area_m (m : MeasurableSet S) : Measurable (area S) := by
  let G : (PhasePoint × Y) × PhasePoint → PhasePoint × PhasePoint × Y :=
    fun x => (x.1.1,x.2,x.1.2)
  have g : Measurable G := measurable_fst.fst.prodMk
    (measurable_snd.prodMk measurable_fst.snd)
  exact measurable_measure_prodMk_left (g m)

lemma fold (ν : Measure Y) [SFinite ν] (m : MeasurableSet S) (mf : Measurable f) :
    ∫⁻ x, weigh S f x ∂(volume.prod (volume.prod ν)) =
      ∫⁻ x, area S x * f x ∂(volume.prod ν) := by
  rw [lintegral_prod _ (weigh_m m mf).aemeasurable,lintegral_prod (fun x => area S x * f x)
    ((area_m m).mul mf).aemeasurable]
  apply lintegral_congr
  intro p
  rw [lintegral_prod_symm (fun x => weigh S f (p,x)) ((weigh_m m mf).comp measurable_prodMk_left).aemeasurable]
  apply lintegral_congr
  intro y
  have a : MeasurableSet {z : PhasePoint | (p,z,y) ∈ S} :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)) m
  change ∫⁻ z, ({z : PhasePoint | (p,z,y) ∈ S}).indicator (fun _ => f (p,y)) z = _
  rw [lintegral_indicator a,setLIntegral_const,mul_comm]
  rfl

end
end CoulombR12.CycleCentre
