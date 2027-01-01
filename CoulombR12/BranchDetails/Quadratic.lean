import CoulombR12.Fork.Theorem
import CoulombR12.ComparisonDetails.Fork

/-! The integrated ordinary-branch estimate pays at the square of the discarded-velocity scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BranchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Returns
open scoped Interval
set_option synthInstance.maxSize 8192

set_option maxRecDepth 6000
open Fork Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {T r D C R : ℝ} {P : Density T} {X Y : ℝ → PhasePoint}

lemma budget (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (dn : 0 ≤ D) (rn : 0 ≤ R)
    (rp : 0 < r) (ru : r ≤ 1) :
    bill T R r + r⁻¹*r⁻¹*total P C D R (r^100) r (r^10) ≤ constant P C D R*r^2 := by
  obtain ⟨i,j,k⟩ := positives P tn cn dn rn
  rw [accounting P C D R rp]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one rp.le ru (by decide : 2 ≤ 6)) j))
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rp.le ru (by decide : 2 ≤ 138)) k)).trans ?_
  unfold constant
  linarith [sq_nonneg r]

theorem quadratic (g : BadLength P C) (cn : 0 ≤ C) (f : Parent T D X) (h : Parent T D Y)
    (rp : 0 < r) (ru : r ≤ 1) (pt : r^100 ≤ T) (j : 0 < R) (x y : R3) :
    ((law T R).prod (law T R)) (hit P X Y x y R (r^100) 0) ≤
      ENNReal.ofReal (constant P C D R * r^2) := by
  have pp : 0 < r^100 := by positivity
  have tn := pp.le.trans pt
  have u := Fork.cost (p:=r^100) (δ:=r^10) (r:=r) (R:=R) g cn f h pp pt rp ru j.le (pow_pos rp 10) (pow_le_one₀ rp.le ru) x y
  refine ((trim tn P f.cont h.cont x y (r^100) j rp).trans
    (add_le_add le_rfl (mul_le_mul_right u _))).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity), ←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add (bill_nn tn _ _) ?_]
  · exact ENNReal.ofReal_le_ofReal (budget P tn cn f.nn j.le rp ru)
  have w := mul_pos (widen_pos P tn f.nn j.le) pp
  have := sum_nn P tn cn f.nn j.le w.le (pow_pos rp 10).le r
  unfold total
  positivity

end
end CoulombR12.BranchDetails
