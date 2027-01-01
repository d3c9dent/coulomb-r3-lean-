import CoulombR12.Lag.Physical

/-! Two estimates for each oriented term of the secant integral, on an arbitrary measurable part of the common interval. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

variable {f g : ℝ → ℝ} {E : Set ℝ}
open Passages.Mixed (kick Control)
variable (np : 0 < N) (r : Regular u f) (t : Regular v g)
    (me : MeasurableSet E) (l : E ⊆ Icc 0 u) (m : E ⊆ Icc 0 v)

def oriented (N : ℝ) (f g : ℝ → ℝ) (E : Set ℝ) :=
  ∫ x in E, (g x)⁻¹ * (N * f x^2)⁻¹

def k (N : ℝ) (f g : ℝ → ℝ) (x : ℝ) := secantKernel 2 N (f x) (g x)

include np r t l m

lemma orient_int : IntegrableOn (fun x => (g x)⁻¹ * (N*f x^2)⁻¹) E := by
  have h := Mixed.crop r (min_le_left u v)
  have i := Mixed.crop t (min_le_right u v)
  have c : ContinuousOn (fun x => (g x)⁻¹ * (N*f x^2)⁻¹) (Icc 0 (min u v)) :=
    (i.cont.inv₀ (fun x h => (i.pos x h).ne')).mul
      ((continuousOn_const.mul (h.cont.pow 2)).inv₀ fun x a =>
        (mul_pos np (pow_pos (h.pos x a) 2)).ne')
  exact (c.integrableOn_compact isCompact_Icc).mono_set
    fun x h => ⟨(l h).1,le_min (l h).2 (m h).2⟩

lemma kernel_int : IntegrableOn (k N f g) E :=
  ((Repeat.continuous np (Mixed.crop r (min_le_left u v)) (Mixed.crop t (min_le_right u v)) 2
    ).integrableOn_compact isCompact_Icc).mono_set
      fun _x h => ⟨(l h).1,le_min (l h).2 (m h).2⟩

include me

theorem split : (∫ x in E, k N f g x) = 2*(oriented N f g E + oriented N g f E) := by
  unfold oriented
  rw [← integral_add (orient_int np r t l m) (orient_int np t r m l),← integral_const_mul]
  apply setIntegral_congr_fun me
  intro x h
  have a := r.pos x (l h)
  have b := t.pos x (m h)
  unfold k secantKernel
  field_simp

lemma nn : 0 ≤ oriented N f g E :=
  setIntegral_nonneg me fun x h => by positivity [r.pos x (l h),t.pos x (m h)]

theorem first (h : ∀ x ∈ E, (g x)⁻¹ ≤ R) : oriented N f g E ≤ R*kick N f E := by
  unfold oriented kick
  rw [← integral_const_mul]
  apply setIntegral_mono_on (orient_int np r t l m) ((Mixed.integrable np r l 2).const_mul _) me
  intro x a
  exact mul_le_mul_of_nonneg_right (h x a) (by positivity)

theorem second (h : ∀ x ∈ E, (f x)⁻¹ ≤ R) (rp : 0 ≤ R) :
    oriented N f g E ≤ R*Real.sqrt (kick N f E * kick N g E) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Mixed.schwarz np r t me l m) rp)
  rw [← integral_const_mul]
  apply setIntegral_mono_on (orient_int np r t l m) ((Mixed.product_int np r t l m).const_mul _) me
  intro x a
  have fx := r.pos x (l a)
  have gx := t.pos x (m a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x a) (by positivity))
  exact le_of_eq (by field_simp)


end
end CoulombR12.CycleMix
