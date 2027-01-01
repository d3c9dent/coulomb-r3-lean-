import CoulombR12.JacobianDetails.Rows

/-! Jacobi trace with scalar output rows. There is no further factor for components, vertices or times. -/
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

variable {p : Lead V} {h : Remainder V}

theorem diagonal (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) (t : ℝ) :
    L.diagonal ha A (boost g) t =
      ∑ i, ∑ k, entry ha g (L.column ha A t i (basis k)) t i k := by
  change tr (((boost g) (projIcc 0 a ha t)).comp (L.green ha A t t)) = _
  rw [tr_rows]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr,LinearMap.trace_eq_sum_inner _ basis]
  rfl

lemma Rows.trace_point (s : Rows L ha A g P η Y p h) (t : ℝ) (ht : L.off a t) :
    |L.diagonal ha A (boost g) t| ≤ Y*sumRow h t := by
  rw [diagonal,sumRow,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  exact (s.bound t ht i k t ht i k).trans_eq (by rw [s.silent t ht,zero_add])

theorem Rows.trace (s : Rows L ha A g P η Y p h) (hy : 0 ≤ Y)
    (hi : IntegrableOn (L.diagonal ha A (boost g)) (Icc 0 a)) :
    |∫ t in Icc 0 a, L.diagonal ha A (boost g) t| ≤ η*Y := by
  rw [←Real.norm_eq_abs,mul_comm η]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left s.h_le hy)
  rw [←integral_const_mul]
  apply integral_mono_ae hi.norm (s.h_int.const_mul _)
  filter_upwards [L.off_ae] with t ht
  rw [Real.norm_eq_abs]
  exact s.trace_point _ ht

end
end CoulombR12.JacobianDetails
