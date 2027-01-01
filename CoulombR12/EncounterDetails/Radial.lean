import CoulombR12.Scattering.Direction
import CoulombR12.ScatteringLaw.Square

/-! The speed in dimensionless variables and the exact weighted radial substitution, including derivative at zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EncounterDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Scattering
open KeplerVolume (state)
open scoped Interval RealInnerProductSpace
variable {t σ N Q A p r s H P : ℝ} {z : PhasePoint} {x v : R3}

open Passages

theorem speed (hn : 0 < N) (hp : 0 < p) (hq : 0 < Q) (hy : x ≠ 0) (k : Bool) (v : R3) :
    (‖velocity N (p • x,Q • v) k‖/Q)^2 =
      ‖v‖^2 + 4*Q/(effective N Q*p*‖x‖) := by
  have a : ((p • x,Q • v) : PhasePoint).1 ≠ 0 := smul_ne_zero hp.ne' hy
  have b := norm_pos_iff.mpr hy
  rw [div_pow,velocity_sq hn a,energy]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hq,effective]
  field_simp
  ring

theorem radial_differential (h : 0 < A) (r : ℝ) :
    let s := fun t : ℝ => Real.sqrt (t^2+A)
    HasDerivAt s (r/s r) r ∧ s r * deriv s r = r := by
  let s := fun t : ℝ => Real.sqrt (t^2+A)
  have l : 0 < r^2+A := by positivity
  have p : 0 < s r := Real.sqrt_pos.mpr l
  have b : HasDerivAt (fun t : ℝ => t^2+A) (2*r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const A)
  have d : HasDerivAt s (r/s r) r := by
    have u : 2*r/(2*s r) = r/s r := by field_simp
    rw [←u]
    exact b.sqrt l.ne'
  change _ ∧ s r * deriv s r = r
  exact ⟨d,by rw [d.deriv,mul_div_cancel₀ _ p.ne']⟩

theorem radial (a : 0 ≤ A) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r * f (Real.sqrt (r^2+A))) =
      ∫⁻ s : ℝ in Ioi (Real.sqrt A), ENNReal.ofReal s * f s := by
  let q := fun r : ℝ => r^2
  have i : InjOn q (Ioi (Real.sqrt A)) := by
    intro x hx y hy eq
    exact (sq_eq_sq₀ ((Real.sqrt_nonneg _).trans (mem_Ioi.mp hx).le)
      ((Real.sqrt_nonneg _).trans (mem_Ioi.mp hy).le)).mp eq
  have m : q '' Ioi (Real.sqrt A) = Ioi A := by
    ext z
    constructor
    · rintro ⟨r,hr,rfl⟩
      have u := mem_Ioi.mp hr
      exact (Real.sqrt_lt a (by linarith [Real.sqrt_nonneg A])).mp u
    intro hz
    have u := mem_Ioi.mp hz
    exact ⟨Real.sqrt z,Real.sqrt_lt_sqrt a u,Real.sq_sqrt (a.trans u.le)⟩
  have d (x : ℝ) (_ : x ∈ Ioi (Real.sqrt A)) : HasDerivWithinAt q (2*x) (Ioi (Real.sqrt A)) x :=
    HasDerivAt.hasDerivWithinAt (by simpa [q] using hasDerivAt_pow 2 x)
  rw [←ScatteringLaw.square,←m,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi d i]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h := (Real.sqrt_nonneg _).trans_lt (mem_Ioi.mp hr)
  dsimp only [q]
  rw [Real.sqrt_sq h.le,←mul_assoc,abs_of_pos (by positivity : 0 < 2*r),
    ←ENNReal.ofReal_mul (by positivity),show 2*r*(1/2)=r by ring]

end
end CoulombR12.EncounterDetails
