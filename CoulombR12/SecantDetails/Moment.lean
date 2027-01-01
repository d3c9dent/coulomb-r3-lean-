import CoulombR12.Mixed.Both

/-! Pass from the time-centred integral to the radial integral exactly, then apply Cauchy–Schwarz on a common measurable set with different full prefixes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SecantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

def radial (K N : ℝ) (r q : ℝ → ℝ) (J : Set ℝ) :=
  ∫ t in J, r t * secantKernel K N (r t) (q t)
def reciprocal (N : ℝ) (r q : ℝ → ℝ) (J : Set ℝ) := ∫ t in J, (N*r t*q t)⁻¹

variable (np : 0 < N) (F : Regular s r) (G : Regular u q)
    (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
include np F G l m

omit l m in
lemma kernel (K : ℝ) :
    ContinuousOn (fun t => secantKernel K N (r t) (q t)) (Icc 0 (min s u)) := by
  have g : Icc (0:ℝ) (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left ..)
  have h : Icc (0:ℝ) (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right ..)
  exact Repeat.continuous np ⟨F.cont.mono g,fun t ht => F.pos _ (g ht)⟩
    ⟨G.cont.mono h,fun t ht => G.pos _ (h ht)⟩ K

lemma times (K : ℝ) {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 s)) :
    IntegrableOn (fun t => f t * secantKernel K N (r t) (q t)) J :=
  (((h.mono (Icc_subset_Icc_right (min_le_left s u))).mul
    (kernel np F G K)).integrableOn_compact isCompact_Icc).mono_set
      fun _ ht => ⟨(l ht).1,le_min (l ht).2 (m ht).2⟩

variable (me : MeasurableSet J)
include me

lemma radial_eq (K : ℝ) :
    radial K N r q J = K * (reciprocal N r q J + kick N q J) := by
  rw [radial, reciprocal, kick,←integral_add (product_int np F G l m) (Mixed.integrable np G m 2),
    ←integral_const_mul]
  apply setIntegral_congr_fun me
  intro t ht
  have g := F.pos t (l ht)
  have h := G.pos t (m ht)
  dsimp only
  unfold secantKernel
  field_simp

theorem moment (kp : 0 ≤ K)
    (near : ∀ t ∈ J, c * Q * |t-τ| ≤ r t) :
    c * Q * onSet K N r q J τ ≤ radial K N r q J ∧
    radial K N r q J = K * (reciprocal N r q J + kick N q J) ∧
    radial K N r q J ≤ K * (Real.sqrt (impulse N s r * impulse N u q) + impulse N u q) := by
  have eq := radial_eq np F G l m me K
  refine ⟨?_,eq,eq.le.trans ?_⟩
  · rw [onSet,radial,←integral_const_mul]
    refine setIntegral_mono_on ((moment_int np F G l m K τ).const_mul _)
      (times np F G l m K F.cont) me ?_
    intro t ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (near t ht)
      (by unfold secantKernel; positivity [F.pos t (l ht),G.pos t (m ht)])
  · have d := kick_le np F l
    have e := kick_le np G m
    have h := kick_nonneg np r J
    have g := kick_nonneg np q J
    exact mul_le_mul_of_nonneg_left (add_le_add ((schwarz np F G me l m).trans
      (Real.sqrt_le_sqrt (mul_le_mul d e g (h.trans d)))) e) kp

end
end CoulombR12.SecantDetails
