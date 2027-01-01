import CoulombR12.ScatteringLaw.Measurable

/-! The exact radial Jacobian for Kepler scattering, including the zero-speed endpoint. -/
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

/-- Exact substitution r dr = d(r² + A)/2.  No lower bound on r. -/
lemma square (A : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ z in Ioi A, ENNReal.ofReal (1/2) * f (Real.sqrt z)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * f (Real.sqrt (r^2+A)) := by
  let q (r : ℝ) := r^2+A
  have i : InjOn q (Ioi 0) := by
    intro a ha b hb h
    exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp (add_right_cancel h)
  have m : q '' Ioi 0 = Ioi A := by
    ext z
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact lt_add_of_pos_left A (pow_pos (mem_Ioi.mp hr) 2)
    intro hz
    have d := sub_pos.mpr (mem_Ioi.mp hz)
    exact ⟨Real.sqrt (z-A),Real.sqrt_pos.mpr d,by unfold q;rw [Real.sq_sqrt d.le,sub_add_cancel]⟩
  have l (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivWithinAt q (2*x) (Ioi 0) x := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [q] using ((hasDerivAt_pow 2 x).add_const A)
  rw [← m,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi l i]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h := mem_Ioi.mp hr
  dsimp only
  rw [← mul_assoc,abs_of_pos (by positivity : 0 < 2*r),← ENNReal.ofReal_mul (by positivity),
    show 2*r*(1/2)=r by ring]

lemma radix (a : 0 ≤ A) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * f (Real.sqrt (r^2+A))) ≤
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * f r := by
  rw [← square]
  apply le_trans (lintegral_mono_set (Ioi_subset_Ioi a))
  rw [square]
  exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun r h => by
    rw [add_zero,Real.sqrt_sq (mem_Ioi.mp h).le])

end
end CoulombR12.ScatteringLaw
