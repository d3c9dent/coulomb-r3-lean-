import CoulombR12.Rectangular.Shared

/-! Second moment inequality for the number of separated launch velocities, before absorption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TargetDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional Returns
open ContinuousLinearMap (adjoint adjoint_inner_left)
variable {T R M N Q p c d a b r q h k L ε A : ℝ}
  {f : R3 →L[ℝ] ℝ} {B B' X X' P : R3 →L[ℝ] R3} {j v j' u w w' g x y : R3}
set_option synthInstance.maxSize 8192

theorem moment {X ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [Fintype ι] (S : ι → Set X) (m : ∀ i, MeasurableSet (S i)) (l : ν.real univ ≤ L)
    (lp : 0 < L) (pp : 0 < p) (an : 0 ≤ A)
    (mass : ∀ i, p^(1/40000:ℝ) ≤ ν.real (S i))
    (common : ∀ i j, i ≠ j → ν.real (S i ∩ S j) ≤ A*p^(1/100:ℝ)) :
    let n : ℝ := Fintype.card ι
    n^2 * p^(2*(1/40000):ℝ) ≤ L^2*n + L*A*n^2*p^(1/100:ℝ) := by
  let n : ℝ := Fintype.card ι
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have a : n*p^(1/40000:ℝ) ≤ ∑ i, ν.real (S i) := by
    simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mass i)
  have b (i : ι) : (∑ j, ν.real (S i ∩ S j)) ≤ L + n*(A*p^(1/100:ℝ)) := by
    have e : ∀ j, ν.real (S i ∩ S j) ≤ (if i = j then L else 0) + A*p^(1/100:ℝ) := by
      intro j
      split_ifs with h
      · exact (measureReal_mono (subset_univ _)).trans
          (l.trans (le_add_of_nonneg_right (by positivity)))
      · simpa using common i j h
    simpa [Finset.sum_add_distrib,n] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)
  have d : (∑ i, ∑ j, ν.real (S i ∩ S j)) ≤ n*(L+n*(A*p^(1/100:ℝ))) := by
    simpa [n,mul_add] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => b i)
  have h := (pow_le_pow_left₀ (by positivity) a 2).trans
    ((moment_pair S m l lp).trans (mul_le_mul_of_nonneg_left d lp.le))
  rw [mul_pow,sq (p^_),←Real.rpow_add pp,←two_mul] at h
  exact h.trans_eq (by dsimp [n];ring)

end
end CoulombR12.TargetDetails
