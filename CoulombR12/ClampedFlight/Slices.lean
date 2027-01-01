import CoulombR12.ClampedFlight.Region

/-! Exact slice lengths in the time triangle. The integrable majorant works for arbitrary Bochner integrable forces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

def cost (b : ℝ) (force : ℝ → R3) (t s : ℝ) :=
  (triangle b).indicator (fun w => ‖force w.2‖) (t,s)

lemma costI (e : IntegrableOn force (uIcc a b)) :
    Integrable (uncurry (cost b force))
      ((volume.restrict (uIcc a b)).prod (volume.restrict (uIcc a b))) := by
  let μ := (volume : Measure ℝ).restrict (uIcc a b)
  let : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_uIcc.measure_lt_top⟩
  have i : Integrable (fun t => ‖force t‖) μ := e.norm
  exact (i.comp_snd μ).indicator (measurable_triangle _)

lemma row_le (e : t ∈ uIcc a b) :
    ‖∫ s in t..b, force s‖ ≤ ∫ s in uIcc a b, cost b force t s := by
  have me : MeasurableSet {s | (t,s) ∈ triangle b} :=
    (measurable_const.prodMk measurable_id) (measurable_triangle b)
  have eq : cost b force t = {s | (t,s) ∈ triangle b}.indicator (fun s => ‖force s‖) := rfl
  rw [eq,setIntegral_indicator me,row e]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq
    integral_Icc_eq_integral_Ioc.symm

lemma length (a s : ℝ) : volume.real (uIcc a s) = |s-a| := by
  rw [measureReal_def]
  rcases le_total a s with h|h
  · rw [uIcc_of_le h,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
  rw [uIcc_of_ge h,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr h),
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]

lemma column_eq (e : s ∈ uIcc a b) :
    (∫ t in uIcc a b, cost b force t s) = |s-a| * ‖force s‖ := by
  have me : MeasurableSet {t | (t,s) ∈ triangle b} :=
    (measurable_id.prodMk measurable_const) (measurable_triangle b)
  have eq : (fun t => cost b force t s) = {t | (t,s) ∈ triangle b}.indicator
      (fun _ => ‖force s‖) := rfl
  rw [eq,setIntegral_indicator me,column e,setIntegral_const,length,smul_eq_mul]

end
end CoulombR12.ClampedFlight
