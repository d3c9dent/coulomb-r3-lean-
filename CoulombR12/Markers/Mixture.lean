import CoulombR12.Markers.Bump

/-! Normalized auxiliary input and convex mixing without changing the support pattern. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.Main (probability_of_mass)

lemma mass (I : Initial) : (∫ z, I.p z) = 1 := by
  let D := Warm.ofInitial I
  have e : D.solution.f 0 = I.p := D.solution_initial
  rw [← e]
  exact Window.mass_one _ (left_mem_Icc.mpr D.positive.le)

lemma positive (rp : 0 < R) : 0 < ∫ z, raw R z :=
  (regular R).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (compact rp) (nonnegative R) (x:=(0,0)) ((pattern rp).core 0 (by rw [norm_zero]; positivity)).ne'

def auxiliary (rp : 0 < R) : Initial where
  p z := (∫ w, raw R w)⁻¹ * raw R z
  compact := (compact rp).mul_left (f:=fun _ => (∫ w,raw R w)⁻¹)
  smooth := contDiff_const.mul (regular R)
  nn z := mul_nonneg (inv_pos.mpr (positive rp)).le (nonnegative _ _)
  prob := probability_of_mass (fun z => mul_nonneg (inv_pos.mpr (positive rp)).le (nonnegative R z))
    (by rw [integral_const_mul,inv_mul_cancel₀ (positive rp).ne'])

lemma shape (rp : 0 < R) : Pattern (auxiliary rp).p R := by
  have h := inv_pos.mpr (positive rp)
  exact ⟨fun z nz => (pattern rp).bound z (right_ne_zero_of_mul nz),
    fun x k => mul_pos h ((pattern rp).core x k),
    fun i x k => mul_pos h ((pattern rp).mark i x k)⟩

def mix (I J : Initial) (ap : 0 < a) (au : a ≤ 1) : Initial where
  p z := (1-a)*I.p z + a*J.p z
  compact := (I.compact.mul_left (f:=fun _ => 1-a)).add (J.compact.mul_left (f:=fun _ => a))
  smooth := (contDiff_const.mul I.smooth).add (contDiff_const.mul J.smooth)
  nn z := add_nonneg (mul_nonneg (sub_nonneg.mpr au) (I.nn z)) (mul_nonneg ap.le (J.nn z))
  prob := by
    apply probability_of_mass
      (fun z => add_nonneg (mul_nonneg (sub_nonneg.mpr au) (I.nn z)) (mul_nonneg ap.le (J.nn z)))
    have i := I.smooth.continuous.integrable_of_hasCompactSupport I.compact (μ:=volume)
    have j := J.smooth.continuous.integrable_of_hasCompactSupport J.compact (μ:=volume)
    rw [integral_add (i.const_mul _) (j.const_mul _),
      integral_const_mul,integral_const_mul,mass,mass]
    ring

lemma mixture (rp : 0 < R) (g : Dependence.Supported I.p R) (h : Pattern J.p R)
    (ap : 0 < a) (au : a ≤ 1) : Pattern (mix I J ap au).p R := by
  constructor
  · intro z e
    by_cases k : J.p z = 0
    · have i : I.p z ≠ 0 := by
        intro d
        apply e
        change (1-a)*I.p z + a*J.p z = 0
        rw [k,d,mul_zero,mul_zero,add_zero]
      have m : ‖z‖ ≤ 4*R := (g z i).trans (by linarith)
      exact ⟨Or.inl (mem_closedBall_zero_iff.mpr ((norm_fst_le _).trans m)),
        Or.inl (mem_closedBall_zero_iff.mpr ((norm_snd_le _).trans m))⟩
    exact h.bound _ k
  · exact fun x k => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr au) (I.nn _))
      (mul_pos ap (h.core _ k))
  exact fun i x k => add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr au) (I.nn _))
    (mul_pos ap (h.mark i x k))

end
end CoulombR12.Markers
