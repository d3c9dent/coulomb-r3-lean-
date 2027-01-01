import CoulombR12.Dependence.Convolution

/-! An exponential majorant with an exact factor-two improvement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

def exponent (P : Density T) (R : ℝ) :=
  4 * multiplier (radius P R) * growth P * P.cf

def envelope (P : Density T) (R δ t : ℝ) :=
  (2 * multiplier (radius P R) * growth P * δ) * Real.exp (exponent P R*t)

lemma envelope_cont (P : Density T) (R δ : ℝ) : Continuous (envelope P R δ) := by
  unfold envelope; fun_prop

lemma envelope_pos (P : Density T) (R : ℝ) (dp : 0 < δ) (t : ℝ) :
    0 < envelope P R δ t := by
  have := multiplier_pos (radius P R)
  have := growth_pos P
  unfold envelope
  positivity

lemma envelope_mono (P : Density T) (R : ℝ) (dp : 0 < δ) : Monotone (envelope P R δ) := by
  have := multiplier_pos (radius P R)
  have := growth_pos P
  have := P.hcf
  intro s t st
  unfold envelope exponent
  gcongr

lemma area (P : Density T) (R δ t : ℝ) :
    multiplier (radius P R) * estimate P δ (cost (envelope P R δ) t) =
      envelope P R δ t / 2 := by
  let a := exponent P R
  let θ := envelope P R δ
  have d (s : ℝ) : HasDerivAt θ (a * θ s) s := by
    have k := (((hasDerivAt_id' s).const_mul a).exp).const_mul
      (2 * multiplier (radius P R) * growth P * δ)
    refine k.congr_deriv ?_
    unfold θ envelope
    change _ = a * (_ * Real.exp (a*s))
    ring
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=θ) (f':=fun s => a * θ s)
    (a:=0) (b:=t) (fun s _ => d s) (((envelope_cont P R δ).intervalIntegrable _ _).const_mul _)
  rw [intervalIntegral.integral_const_mul,show θ 0 = 2*multiplier (radius P R)*growth P*δ by
    simp [θ,envelope] ] at j
  change 4 * multiplier (radius P R) * growth P * P.cf * cost θ t =
    θ t - 2*multiplier (radius P R)*growth P*δ at j
  change multiplier (radius P R) * ((δ + 2*P.cf*cost θ t) * growth P) = θ t / 2
  linarith only [j]

lemma size (P : Density T) (R : ℝ) (ep : 0 < ε) :
    ∃ δ > 0, envelope P R δ T ≤ min ε 1 := by
  let a := 2 * multiplier (radius P R) * growth P * Real.exp (exponent P R*T)
  have m := multiplier_pos (radius P R)
  have g := growth_pos P
  have p : 0 < a := by unfold a; positivity
  refine ⟨min ε 1/a,by positivity,?_⟩
  unfold envelope
  rw [mul_right_comm]
  exact (mul_div_cancel₀ (min ε 1) p.ne').le

end
end CoulombR12.Dependence
