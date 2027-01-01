import CoulombR12.Variation.Parts

/-! Uniform action bound in terms of the two endpoint corrections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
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
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

def cost (P : Density T) (d : ℝ) := T*((d⁻¹)^2+P.M*(1+T*d⁻¹)^2)

theorem cost_nn (P : Density T) (d : ℝ) (h : 0 ≤ T) : 0 ≤ cost P d :=
  mul_nonneg h (add_nonneg (sq_nonneg _) (mul_nonneg P.m_nonneg (sq_nonneg _)))

namespace Flight
variable (F : Flight P f u j a b)
include F

theorem interior (d0 : 0 < d) (h : d ≤ b-a) (v w : R3) :
    score P 0 (fun t => f t + line a v (slope a b v w) t)
        (fun t => u t + slope a b v w) a b ≤
      ⟪f b + (2:ℝ) • w,u b⟫ - ⟪(2:ℝ) • v,u a⟫ + cost P d*(‖v‖+‖w‖)^2 := by
  let A := (d⁻¹)^2+P.M*(1+T*d⁻¹)^2
  have n : 0 ≤ A := add_nonneg (sq_nonneg _) (mul_nonneg P.m_nonneg (sq_nonneg _))
  have e (t) (ht : t ∈ Icc a b) :
      ‖slope a b v w‖^2+P.M*‖line a v (slope a b v w) t‖^2 ≤ A*(‖v‖+‖w‖)^2 := by
    apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (slope_norm d0 h v w) 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (line_norm F.ha F.hb ht d0 h v w) 2) P.m_nonneg)).trans_eq
    unfold A
    ring
  apply (F.parts v _ e).trans
  rw [at_right F.lt,cost,mul_assoc T]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [F.ha,F.hb])
    (mul_nonneg n (sq_nonneg _)))

end Flight

end
end CoulombR12.Variation
