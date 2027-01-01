import CoulombR12.ScatteringLaw.Rotation

/-! Haar averages are radial and preserve Lebesgue integrals. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

open Rotation (SO haar matrix)

def act (g : SO) : R3 ≃ₗᵢ[ℝ] R3 := Unitary.linearIsometryEquiv (g⁻¹).val

lemma mul_act (g h : SO) (x : R3) : act (g*h) x = act h (act g x) := by
  change matrix (g*h)⁻¹ x = _
  rw [mul_inv_rev]
  rfl

lemma act_trans (x y : R3) (h : ‖x‖ = ‖y‖) : ∃ g : SO, act g x = y := by
  obtain ⟨g,k⟩ := Rotation.transitive x y h
  exact ⟨g⁻¹,by change matrix (g⁻¹)⁻¹ x = _;rwa [inv_inv]⟩

lemma joint : Continuous (fun p : R3 × SO => act p.2 p.1) := by
  exact (Rotation.cont.comp continuous_snd.inv).clm_apply continuous_fst

def average (f : R3 → ℝ≥0∞) (x : R3) := ∫⁻ g, f (act g x) ∂haar

variable {f : R3 → ℝ≥0∞}

lemma avg_meas (m : Measurable f) : Measurable (average f) :=
  (m.comp joint.measurable).lintegral_prod_right'

lemma common (m : Measurable f) (h : ‖x‖ = ‖y‖) :
    average f y = average f x := by
  obtain ⟨g,rfl⟩ := act_trans x y h
  have a : Measurable (fun g => f (act g x)) :=
    m.comp ((Rotation.orbit x).comp (show Measurable (fun g : SO => g⁻¹) from continuous_inv.measurable))
  simpa only [average,mul_act] using (measurePreserving_mul_left haar g).lintegral_comp a

lemma avg_int (m : Measurable f) :
    (∫⁻ x, average f x) = ∫⁻ x, f x := by
  unfold average
  rw [lintegral_lintegral_swap (f:=fun x g => f (act g x)) (m.comp joint.measurable).aemeasurable]
  simp_rw [fun g => (act g).measurePreserving.lintegral_comp m]
  simp

def axis : R3 := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
lemma axis_unit : ‖axis‖ = 1 := by simp [axis]

def profile (f : R3 → ℝ≥0∞) (r : ℝ) := average f (r • axis)

lemma prof_meas (m : Measurable f) : Measurable (profile f) :=
  (avg_meas m).comp (measurable_id.smul (measurable_const (a:=axis)))

lemma prof_eq (m : Measurable f) (x : R3) : profile f ‖x‖ = average f x :=
  common m (by rw [norm_smul,axis_unit,Real.norm_eq_abs,abs_norm,mul_one])

end
end CoulombR12.ScatteringLaw
