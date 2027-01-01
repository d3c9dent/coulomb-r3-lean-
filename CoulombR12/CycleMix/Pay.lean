import CoulombR12.CycleMix.Kernel

/-! Passage from the physical interval integrals to the nonnegative kernel used in the graph expansion. -/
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

def pay (N : ℝ) (f g : ℝ → ℝ) (E : Set ℝ) (a : ℝ → ℝ) :=
  ∫⁻ x in E, ENNReal.ofReal (k N f g x) * ENNReal.ofReal (a x)

variable {a b : ℝ → ℝ}

lemma pay_swap (N : ℝ) (f g : ℝ → ℝ) (E : Set ℝ) (a : ℝ → ℝ) :
    pay N f g E a = pay N g f E a := by
  unfold pay k secantKernel
  apply lintegral_congr
  intro x
  congr 2
  ring

include me in
theorem pay_mono (N : ℝ) (f g : ℝ → ℝ) (h : ∀ x ∈ E, a x ≤ b x) :
    pay N f g E a ≤ pay N f g E b :=
  setLIntegral_mono' me fun x h' => mul_le_mul_right (ENNReal.ofReal_le_ofReal (h x h')) _

include np r t me l m

theorem pay_bound (h : ∀ x ∈ E, a x ≤ b x)
    (z : ∀ x ∈ E, 0 ≤ b x) (i : IntegrableOn (fun x => b x*k N f g x) E) :
    pay N f g E a ≤ ENNReal.ofReal (∫ x in E, b x*k N f g x) := by
  refine (pay_mono me N f g h).trans_eq ?_
  have pos (x) (h : x ∈ E) : 0 ≤ k N f g x := by
    unfold k secantKernel
    positivity [r.pos x (l h),t.pos x (m h)]
  rw [ofReal_integral_eq_lintegral_ofReal i]
  · unfold pay
    refine setLIntegral_congr_fun me fun x hx => ?_
    rw [ENNReal.ofReal_mul (z x hx),mul_comm]
  exact (ae_restrict_mem me).mono fun x hx => mul_nonneg (z x hx) (pos x hx)

theorem pay_const (cn : 0 ≤ C) (h : ∀ x ∈ E, a x ≤ C) :
    pay N f g E a ≤ ENNReal.ofReal (C*(∫ x in E, k N f g x)) := by
  rw [← integral_const_mul]
  exact pay_bound np r t me l m (b:=fun _ => C) h (fun _ _ => cn)
    ((kernel_int np r t l m).const_mul _)


end
end CoulombR12.CycleMix
