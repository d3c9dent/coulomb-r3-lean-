import CoulombR12.MarkDetails.Minimum

/-! At the exact 9β/8 boundary the two gains are 5β/32 in total strip mass and β/16 in deflection. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EarlyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Scattering (halfCore)
open MarkDetails (logFee)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R J ψ Ω ν : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

theorem product (np : 0 < N) (qp : 0 < Q) :
    Q^3 * halfCore N Q = N⁻¹ * effective N Q ^ ((3:ℝ)/4) := by
  have mp : 0 < effective N Q := by unfold effective;positivity
  unfold halfCore
  rw [show ((3:ℝ)/4) = -(1/4:ℝ)+1 by norm_num,Real.rpow_add_one mp.ne']
  generalize effective N Q ^ (-(1/4:ℝ)) = t
  unfold effective
  field_simp

theorem small (np : 0 < N) (qp : 0 < Q) (hp : 0 < h) (cn : 0 ≤ C)
    (low : N^β ≤ C*h) (cut : effective N Q ≤ N^(9*β/8)) :
    Q^3/h * halfCore N Q ≤ C*N^(-1-β:ℝ) * effective N Q^((3:ℝ)/4) ∧
    C*N^(-1-β:ℝ) * effective N Q^((3:ℝ)/4) ≤ C*N^(-1-5*β/32:ℝ) := by
  have mp : 0 < effective N Q := by unfold effective;positivity
  constructor
  · rw [div_mul_eq_mul_div,product np qp,div_le_iff₀ hp]
    apply le_trans _ (le_of_eq (by ring :
      (C*h)*(N^(-1-β:ℝ)*effective N Q ^ ((3:ℝ)/4)) =
      C*N^(-1-β:ℝ)*effective N Q ^ ((3:ℝ)/4)*h))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (by positivity))
    rw [←mul_assoc,←Real.rpow_add np,show β+(-1-β)=(-1:ℝ) by ring,Real.rpow_neg np.le,
      Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow mp.le cut
    (by norm_num : (0:ℝ) ≤ 3/4)) (by positivity)).trans ?_
  rw [←Real.rpow_mul np.le,mul_assoc,←Real.rpow_add np]
  exact le_of_eq (by congr 2;ring)

theorem deflection (np : 0 < N) (qp : 0 < Q) (cut : N^(9*β/8) ≤ effective N Q) :
    Real.sqrt (N^β/effective N Q) ≤ N^(-β/16) := by
  have mp : 0 < effective N Q := by unfold effective;positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ mp).mpr ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cut (sq_nonneg _))
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  congr 1
  push_cast
  ring

end
end CoulombR12.EarlyDetails
