import CoulombR12.Scattering.Direction
import CoulombR12.Passages.Scale

/-! Tail at the natural radius and the relation to the larger comparison horizon. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Scattering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open KeplerVolume (state run tendsto_run)
variable {K : KeplerSolution} {N h a b s t u Q H c C p R T : ℝ}
    {x v W : R3} {z : PhasePoint}

open Passages (radius effective radius_sq radius_res)

def error (c C : ℝ) := 2 * (2*C/c)^2

lemma error_pos (cp : 0 < c) (p : 0 < C) : 0 < error c C := by
  unfold error;positivity

lemma rate_radius (np : 0 < N) (qp : 0 < Q) (h : radius N Q ≤ Q*H) :
    rate N Q c C / H ≤ error c C * radius N Q := by
  have rp : 0 < radius N Q := by unfold radius; positivity
  have hp := pos_of_mul_pos_right (rp.trans_le h) qp.le
  have r : 1/(N*Q^2*H) ≤ radius N Q := by
    calc
      _ = radius N Q ^ 2 / (Q*H) := by rw [radius_sq np qp];field_simp
      _ ≤ radius N Q := by rw [div_le_iff₀ (by positivity),sq];gcongr
  unfold rate
  exact (show _ = error c C * (1/(N*Q^2*H)) by unfold error;ring).trans_le
    (mul_le_mul_of_nonneg_left r (by unfold error;positivity))

lemma radius_transfer (np : 0 < N) (qp : 0 < Q) (pp : 0 < p) (cp : 0 < c) (u : 0 < C)
    (hn : 0 < R) (h : (4*C/c*R)^2 ≤ (N*p^2*Q)⁻¹) (a : radius N Q ≤ Q*H) :
    R*p ≤ c/(4*C)*H*Q := by
  have m : 4*C/c*R*p ≤ radius N Q := by
    apply (sq_le_sq₀ (by positivity) (by unfold radius; positivity)).mp
    rw [mul_pow,radius_sq np qp]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp)
  have g := m.trans a
  field_simp at g ⊢
  linarith only [g]

def halfCore (N Q : ℝ) := effective N Q ^ (-(1/4:ℝ))

lemma halfCore_le (np : 0 < N) (qp : 0 < Q) (h : 4^4 ≤ effective N Q)
    (hh : Q*H ≤ 4*radius N Q) : H ≤ halfCore N Q := by
  have n : 0 < effective N Q := by unfold effective; positivity
  have e : (4:ℝ) ≤ effective N Q ^ (1/4:ℝ) := by
    have l := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4^4) h (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),show ((4 : ℕ):ℝ)*(1/4) = 1 by norm_num,
      Real.rpow_one] at l
  rw [radius_res np qp,Real.sqrt_eq_rpow] at hh
  apply le_of_mul_le_mul_left _ qp
  refine hh.trans ?_
  rw [halfCore,← mul_div_assoc,div_le_iff₀ (by positivity),mul_assoc,← Real.rpow_add n]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left e qp.le]

end
end CoulombR12.Scattering
