import CoulombR12.CycleLocal.Short
import CoulombR12.DatedForce.Occupancy

/-! Folding both signed dates costs at most four and preserves their two degrees of freedom. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLong
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}

def dates (a T : ℝ) : Set Dates := Icc (-a) T ×ˢ Icc (-a) T

def fold : Dates → Dates := Prod.map (fun t => |t|) (fun t => |t|)

lemma fold_m : Measurable fold := measurable_id.abs.prodMap measurable_id.abs

lemma folding (h : a ≤ T) :
    Measure.map fold (volume.restrict (dates a T)) ≤ (4:ℝ≥0∞) • volume := by
  have g := Negative.time_cost a T h
  have e : (times T).prod (times T) ≤ (volume : Measure Dates) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have f := Measure.prod_mono g g
  have b : Measurable (fun t : ℝ => |t|) := measurable_id.abs
  rw [Measure.map_prod_map _ _ b b,
    Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    show (2:ℝ≥0∞)*2=4 by norm_num] at f
  rw [Measure.volume_eq_prod]
  refine f.trans ?_
  exact Measure.le_iff.mpr fun E _ => mul_le_mul' le_rfl (e E)

lemma fold_sections (h : a ≤ T) {E : Set (Twin × Dates)} (m : MeasurableSet E)
    {ν : Measure Dates} [SFinite ν] (dom : ν ≤ volume.restrict (dates a T)) :
    (∫⁻ t, volume {z : Twin | (z,fold t) ∈ E} ∂ν) ≤ 4 * volume E := by
  let f : Twin × Dates → Twin × Dates := Prod.map id fold
  have mf : Measurable f := measurable_id.prodMap fold_m
  rw [← show (volume.prod ν) (f ⁻¹' E) = ∫⁻ t, volume {z : Twin | (z,fold t) ∈ E} ∂ν from
      Measure.prod_apply_symm (m.preimage mf),
    ← Measure.map_apply mf m,Measure.volume_eq_prod (α:=Twin) (β:=Dates)]
  have a : Measure.map f ((volume : Measure Twin).prod ν) ≤
      (4:ℝ≥0∞) • (volume.prod volume : Measure (Twin × Dates)) := by
    unfold f
    rw [← Measure.map_prod_map _ _ measurable_id fold_m,Measure.map_id,
      ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl ((Measure.map_mono dom fold_m).trans (folding h))
  exact a E

end
end CoulombR12.CycleLong
