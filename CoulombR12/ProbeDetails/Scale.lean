import CoulombR12.ProbeDetails.Probe

/-! Uniformly throughout the listed range, the lower scale hypotheses in the single-characteristic occupation argument are automatic. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ProbeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ : ℝ} {i : Fin k} {X V Y U : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

theorem scale (ns : 256 ≤ n) (h : ProbeScaleOK n R) :
    0 < R ∧ R ≤ 1 ∧ (n:ℝ)^(-(1/3:ℝ)) ≤ Real.sqrt R ∧
      4 ≤ (n:ℝ)*R*Real.sqrt R := by
  have a : (256:ℝ) ≤ n := by exact_mod_cast ns
  have b : (1:ℝ) ≤ n := by linarith
  have q := zero_lt_one.trans_le b
  have l := h.2.2.1
  have v : (n:ℝ)^(-(1/4:ℝ)) ≤ Real.sqrt R := by
    refine le_trans (b:=Real.sqrt ((n:ℝ)^(-(1/2:ℝ)))) ?_ (Real.sqrt_le_sqrt l)
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul q.le]
    norm_num
  refine ⟨h.1,h.2.1.trans (by norm_num),
    (Real.rpow_le_rpow_of_exponent_le b (by norm_num)).trans v,?_⟩
  have u := mul_le_mul (mul_le_mul_of_nonneg_left l q.le) v (by positivity) (mul_nonneg q.le h.1.le)
  refine le_trans ?_ u
  rw [mul_assoc,←Real.rpow_add q]
  have e : (n:ℝ)*(n:ℝ)^(-(1/2:ℝ) + -(1/4:ℝ)) = (n:ℝ)^(1/4:ℝ) := by
    rw [mul_comm,←Real.rpow_add_one q.ne']
    norm_num
  rw [e]
  have y : (4:ℝ) = (256:ℝ)^(1/4:ℝ) := by
    rw [show (256:ℝ) = (4:ℝ)^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  exact y.le.trans (Real.rpow_le_rpow (by norm_num) a (by norm_num))

end
end CoulombR12.ProbeDetails
