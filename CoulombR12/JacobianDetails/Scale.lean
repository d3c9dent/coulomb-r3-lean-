import CoulombR12.JacobianDetails.Rows
import CoulombR12.JacobianDetails.Blocks

/-! Pass a uniform constant from the response bound to the common row envelope. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

theorem scaled {c : ℝ} (hc : 0 ≤ c) (s : Estimate L ha A g P η (c*Y)) :
    Estimate L ha A g P (c*η) Y := by
  obtain ⟨p,h,b⟩ := s
  let w : Remainder V := fun t i k => c*h t i k
  have eq : sumRow w = fun t => c*sumRow h t := by
    funext t
    simp only [w,sumRow,Finset.mul_sum]
  refine ⟨p,w,b.lead,fun t ht i k => mul_nonneg hc (b.rem t ht i k),?_,b.silent,
    b.p_int,b.p_le,?_,?_⟩
  · intro u hu i l t ht j d
    exact (b.bound u hu i l t ht j d).trans_eq (by unfold w;ring)
  · rw [eq]
    exact b.h_int.const_mul _
  rw [eq,integral_const_mul]
  exact mul_le_mul_of_nonneg_left b.h_le hc

end
end CoulombR12.JacobianDetails
