import CoulombR3.Section1.WeightTotal

/-! Control the variation defined by the supremum over all partitions, on an arbitrary compact time interval including singletons. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ImpulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {k k₀ : ℕ} {S : GroupSystem k} {P : TestGroup k}
  {a b d t r s u c Y g U M C L G A E Q : ℝ}
  {i j : Fin k} {B : Set ℝ}

theorem variation {f F : ℝ → R3} (h : a ≤ b)
    (m : IntervalIntegrable F volume a b)
    (e : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f t - f s = ∫ x in s..t, F x) :
    BoundedVariationOn f (Icc a b) ∧
      (eVariationOn f (Icc a b)).toReal ≤ ∫ x in a..b, ‖F x‖ := by
  have z : eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ x in a..b, ‖F x‖) := by
    unfold eVariationOn
    refine iSup_le fun ⟨n,u,hu,mU⟩ => ?_
    have l (i : ℕ) : u i ≤ u (i+1) := hu (Nat.le_succ i)
    have q (i : ℕ) : edist (f (u (i+1))) (f (u i)) ≤
        ENNReal.ofReal (∫ x in u i..u (i+1), ‖F x‖) := by
      rw [edist_dist,dist_eq_norm,e _ (mU i) _ (mU (i+1))]
      exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm (l i))
    refine (Finset.sum_le_sum fun i _ => q i).trans ?_
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      intervalIntegral.integral_nonneg (l i) fun _ _ => norm_nonneg _)]
    have v (i : ℕ) : u i ∈ uIcc a b := by rw [uIcc_of_le h]; exact mU i
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ =>
      m.norm.mono_set (uIcc_subset_uIcc (v i) (v (i+1))))]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval
      (mU 0).1 (hu (Nat.zero_le n)) (mU n).2 (Eventually.of_forall fun _ => norm_nonneg _) m.norm)
  exact ⟨(z.trans_lt ENNReal.ofReal_lt_top).ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top z).trans_eq
      (ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg h fun _ _ => norm_nonneg _))⟩

def gap (S : GroupSystem k) (i j : Fin k) (t : ℝ) := S.u i t - S.u j t

theorem difference (S : GroupSystem k) (i j : Fin k) :
    BoundedVariationOn (gap S i j) S.J ∧
      (eVariationOn (gap S i j) S.J).toReal ≤
        ∫ t in S.t₀..S.t₁, ‖S.uDeriv i t - S.uDeriv j t‖ := by
  have d (i : Fin k) := S.uDeriv_intervalIntegrable i
  apply variation S.ht ((d i).sub (d j))
  intro a ha b hb
  have v : uIcc a b ⊆ uIcc S.t₀ S.t₁ :=
    uIcc_subset_uIcc (by rw [uIcc_of_le S.ht]; exact ha) (by rw [uIcc_of_le S.ht]; exact hb)
  rw [gap,gap,sub_sub_sub_comm, S.hu_int i _ ha _ hb,S.hu_int j _ ha _ hb]
  exact (intervalIntegral.integral_sub ((d i).mono_set v) ((d j).mono_set v)).symm

end
end CoulombR12.ImpulseDetails
