import CoulombR12.Secants.Box

/-! Exact conversion from scaled velocity to physical volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Param} {H : Set Vars}

def dilate (v : R3) (α : ℝ) : Vars → Vars :=
  Prod.map (fun w => v+α • w) id

lemma dilate_meas (v : R3) (α : ℝ) : Measurable (dilate v α) :=
  by unfold dilate; fun_prop

theorem measure_dilate (v : R3) (hp : 0 < α) :
    Measure.map (dilate v α) volume = ENNReal.ofReal (α^3)⁻¹ • volume := by
  have dim : Module.finrank ℝ R3 = 3 := by simp [R3]
  have m : Measurable (fun w : R3 => α • w) := by fun_prop
  have l := measurePreserving_add_left (volume : Measure R3) v
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map ((fun u : R3 => v+u) ∘ (fun w : R3 => α • w)) id)
    (volume.prod (volume : Measure ℝ)) = _
  rw [← Measure.map_prod_map volume volume
    (l.measurable.comp m) measurable_id,Measure.map_id,← Measure.map_map l.measurable m,
    Measure.map_addHaar_smul _ hp.ne',dim,abs_of_pos (by positivity),Measure.map_smul,l.map_eq,
    Measure.prod_smul_left]
  exact l.measurable.aemeasurable

theorem real_dilate (v : R3) (hp : 0 < α) (hm : MeasurableSet H) :
    volume.real H = α^3 * volume.real (dilate v α ⁻¹' H) := by
  rw [measureReal_def,measureReal_def,← Measure.map_apply (dilate_meas v α) hm,
    measure_dilate _ hp,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

lemma scale_dist (v ξ : R3) (hp : 0 < α) :
    dist (v+α • ξ) v = α*‖ξ‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le]

lemma scale_F (P : Density T) (a b : ℝ) (x v ξ : R3) (hp : 0 < α) :
    ‖F P ((a,(x,v),α),ξ,b)‖ =
      dist (pos P ((a,x),b) (v+α • ξ)) (pos P ((a,x),b) v) / α := by
  simp only [F,sec_ne _ _ _ _ _ hp.ne',Prod.smul_fst,Prod.fst_sub,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos hp,dist_eq_norm,pos]
  rw [show (x,v)+α • ((0,ξ):PhasePoint) = (x,v+α • ξ) by
    ext <;> simp,div_eq_inv_mul]

end
end CoulombR12.Secants
