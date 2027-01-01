import CoulombR12.Escape.Matrix

/-! The exact normalized variational integral in the example, obtained from both derivatives of the Jacobi block. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

open RankTest (matrix matrix_mul matrix_eq B_self speed_self speed_integral)
open Exceptional (blockB)
open Shooting (speed)

lemma duhamel (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (v : R3) :
    blockB P a b z v - (b-a) • v =
      ∫ s in a..b, (b-s) • P.J s (P.move a s z).1 (blockB P a s z v) := by
  have u (s : ℝ) (_ : s ∈ [[a,b]]) :
      HasDerivWithinAt (fun s => b-s) (-1:ℝ) [[a,b]] s :=
    ((hasDerivAt_id' s).const_sub b).hasDerivWithinAt
  let f := fun s => P.J s (P.move a s z).1 (blockB P a s z v)
  have w (s : ℝ) (hs : s ∈ [[a,b]]) :
      HasDerivWithinAt (fun s => speed P a s z v) (f s) [[a,b]] s :=
    (Shooting.speed_deriv P ha (uIcc_subset_Icc ha hb hs) z v).mono (uIcc_subset_Icc ha hb)
  have c : ContinuousOn f [[a,b]] :=
    (Shooting.change_cont P ha z (0,v)).snd.mono (uIcc_subset_Icc ha hb)
  have e := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt u w
    intervalIntegrable_const c.intervalIntegrable
  rw [speed_self P ha,sub_self,zero_smul,zero_sub,ContinuousLinearMap.id_apply] at e
  simp only [neg_smul,one_smul,intervalIntegral.integral_neg,← speed_integral P ha ha hb,
    B_self P ha,show (0 : R3 →L[ℝ] R3) v = 0 from rfl,sub_zero] at e
  exact (by abel : blockB P a b z v - (b-a) • v =
    -((b-a) • v) - -blockB P a b z v).trans e.symm

/-- The displayed integral formula for the normalized shooting derivative
applied to an arbitrary vector. The integrand vanishes at both ends. -/
theorem identity (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : b ≠ a) (z : PhasePoint) (v : R3) :
    matrix P a b z v - v =
      ∫ s in a..b, ((b-s)*(s-a)/(b-a)) •
        P.J s (P.move a s z).1 (matrix P a s z v) := by
  have p := sub_ne_zero.mpr ne
  have e := congrArg ((b-a)⁻¹ • ·) (duhamel P ha hb z v)
  rw [smul_sub,inv_smul_smul₀ p,←intervalIntegral.integral_smul] at e
  have g (r : ℝ) (A : R3 →L[ℝ] R3) : (r • A) v = r • A v := rfl
  rw [matrix_eq P ha hb ne,g]
  refine e.trans (intervalIntegral.integral_congr ?_)
  intro s hs
  dsimp only
  rw [←matrix_mul P ha (uIcc_subset_Icc ha hb hs),g,
    map_smul,smul_smul,smul_smul]
  congr 1
  ring

end
end CoulombR12.ExampleDetails
