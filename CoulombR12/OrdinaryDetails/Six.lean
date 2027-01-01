import CoulombR12.OrdinaryDetails.Two

/-! Sum a common two-ended force envelope with no dependence on the number of available labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open JacobianDetails
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {P η X Y r : ℝ}
    {p q : V} {F : Path a (Op R3)} {k f h : ℝ → ℝ} {t u K m c : ℝ}

theorem six (fn : ∀ t ∈ Icc 0 a, 0 ≤ f t) (hn : ∀ t ∈ Icc 0 a, 0 ≤ h t)
    (fi : IntegrableOn f (Icc 0 a)) (hi : IntegrableOn h (Icc 0 a))
    (fp : (∫ t in Icc 0 a, f t) ≤ P) (he : (∫ t in Icc 0 a, h t) ≤ η)
    (bound : ∀ u, L.off a u → ∀ (i : V) (x : R3), ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 a,
      ‖curve ha F t (diff (L.column ha A u i x t) p q)‖ ≤ leading p q f u i t + Y*h t) :
    Estimate L ha A (pair p q F) (6*P) (6*η) Y := by
  refine ⟨fun u i _ => two p q (leading p q f u i),two p q h,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u _ i _ t ht j d
    exact two_nn p q (ite_nonneg le_rfl (fn t (Ioo_subset_Icc_self ht.1))) j d
  · intro t ht j d
    exact two_nn p q (hn t (Ioo_subset_Icc_self ht.1)) j d
  · intro u hu i l t ht j d
    exact two_bound j d (bound u hu i _ (basis.orthonormal.1 l).le t (Ioo_subset_Icc_self ht.1))
  · intro t _ i l
    by_cases o : i = p ∨ i = q
    · simp [two,leading,o]
    simp [two,(not_or.mp o).1,(not_or.mp o).2]
  · intro u _ i _
    rw [two_sum]
    exact (fi.congr (leading_eq p q f u i a).symm).const_mul _
  · intro u _ i _
    rw [two_sum,integral_const_mul,integral_congr_ae (leading_eq p q f u i a)]
    exact mul_le_mul_of_nonneg_left fp (by norm_num)
  · rw [two_sum]
    exact hi.const_mul _
  rw [two_sum,integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end
end CoulombR12.OrdinaryDetails
