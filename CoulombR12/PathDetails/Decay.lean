import CoulombR12.PaperPowers.Marks
import CoulombR12.AngleDetails.Powers

/-! The initial heavy forecast edge, including any fixed logarithmic loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open Initial (ud regularity)
open PaperPowers Asymptotics

lemma log_gain (k : ℕ) (C : ℝ) (xy : x < y) (h : 0 < z) :
    ∀ᶠ n : ℝ in atTop, C * Real.log n ^ k * n^x < z * n^y := by
  have l := ((AngleDetails.goes k (sub_pos.mpr xy)).const_mul C).eventually
    (gt_mem_nhds (show C * 0 < z by rwa [mul_zero]))
  filter_upwards [l,eventually_gt_atTop (0:ℝ)] with n hd np
  change C * (Real.log n ^ k * n^(-(y-x))) < z at hd
  rw [neg_sub,Real.rpow_sub np,←mul_div_assoc,←mul_div_assoc,←mul_assoc] at hd
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos np _)).mp hd

theorem initial_mark {G J : ℕ} {lam α ψ : ℝ} (h : Mark G J lam α ψ)
    (C : ℝ) (k : ℕ) :
    (fun n : ℝ => C * Real.log n ^ k * n ^ (-1+2*ψ+3*Tree.initial+theta J ψ) *
      (n ^ (-2*ud) + n ^ (ud-regularity))) =o[atTop]
      (fun n : ℝ => 1 / (n*Real.log n)) := by
  have hx := h.single
  have hy := h.pos
  let v := 2*ψ + 3*Tree.initial + theta J ψ
  have l : 0 < -(v + -2*ud) := by
    unfold v Tree.initial η ud
    unfold ud at hx
    linarith
  have r : 0 < -(v + (ud-regularity)) := by
    unfold v Tree.initial η ud regularity
    unfold ud at hx
    linarith
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with n hn
    exact fun h0 => (ne_of_gt (one_div_pos.mpr (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn))) h0).elim
  have t := ((AngleDetails.goes (k+1) l).add (AngleDetails.goes (k+1) r)).const_mul C
  rw [zero_add,mul_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  have e : n^v = n^(-1 + 2*ψ + 3*Tree.initial + theta J ψ) * n := by
    conv => rhs;rhs;rw [← Real.rpow_one n]
    rw [←Real.rpow_add hn]
    congr 1
    unfold v
    ring
  rw [neg_neg,neg_neg,Real.rpow_add hn v, Real.rpow_add hn v,e,pow_succ,one_div,div_inv_eq_mul]
  ring

end
end CoulombR12.PathDetails
