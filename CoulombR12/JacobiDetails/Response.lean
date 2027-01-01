import CoulombR12.JacobiDetails.Norm

/-! The displayed supremum estimate before any specific bounds are chosen for the rows. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.JacobiDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Diagonal Orbit Coordinates
set_option synthInstance.maxSize 8192
variable {n : ℕ} {P Q : GroupSystem n} {V : Set (Fin n)}

open JacobianDetails
variable {a : ℝ} {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V}

theorem bounded (fit : L.Fits a) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) :
    BddAbove (forces L ha A g) := by
  obtain ⟨Y,hy,b⟩ := columns fit ha A
  let C := ∑ i, ∑ _d : Fin 3, ‖g i‖*Y
  have hc : 0 ≤ C := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg (g i)) hy))
  refine ⟨∫ _t in Icc 0 a, C,?_⟩
  rintro z (rfl|⟨u,hu,i,k,rfl⟩)
  · exact integral_nonneg fun _ => hc
  apply setIntegral_mono_on (total_int ha g (L.green_int_time ha A u (fire i (basis k))))
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
  intro t ht
  change total ha g (L.column ha A u i (basis k)) t ≤ C
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro d _
  unfold entry
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [basis.orthonormal.1 d,one_mul]
  exact ((curve ha (g j) t).le_of_opNorm_le ((g j).norm_coe_le_norm _) _).trans
    (mul_le_mul_of_nonneg_left (b u hu i _ (basis.orthonormal.1 k).le t ht) (norm_nonneg (g j)))

theorem response (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ok : (L.matrix ha (stage A (boost g) r)).det ≠ 0) :
    peak L ha (stage A (boost g) r) ≤
      peak L ha A * (1 + sSup (forces L ha (stage A (boost g) r) g)) :=
  resformula fit (attained ha A fit) reg hr ok (bounded fit ha _ g)

end
end CoulombR12.JacobiDetails
