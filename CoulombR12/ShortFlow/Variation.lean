import CoulombR12.ShortFlow.Mixed

/-! A finite difference estimate on a short interval in either direction, proved with a maximum over the interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortFlow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {i j : R3}

lemma curve (F : FlowData a T) (x y z w : PhasePoint) :
    ContinuousOn (four F x y z w) (Icc (-a) T) :=
  (short F x y).1.sub (short F z w).1

lemma variation (F : FlowData a T) (x y z w : PhasePoint)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) :
    four F x y z w t - four F x y z w s =
      ∫ r in s..t, slope F x y r - slope F z w r := by
  have b := uIcc_subset_Icc hs ht
  rw [intervalIntegral.integral_sub ((short F x y).2.1.mono_set b).intervalIntegrable
    ((short F z w).2.1.mono_set b).intervalIntegrable,
    ←(short F x y).2.2 s hs t ht,←(short F z w).2.2 s hs t ht]
  exact sub_sub_sub_comm ..

lemma accumulate (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (init : four F x y z w s = 0) (small : (1+F.M)*|t-s| ≤ 1/2)
    (one : ∀ r ∈ uIcc s t, ‖(path F x y r).1‖ ≤ H)
    (two : ∀ r ∈ uIcc s t, ‖path F y w r‖ ≤ E) :
    ‖four F x y z w t‖ ≤ 2*(F.M*H*E)*|t-s| := by
  have sub := uIcc_subset_Icc hs ht
  have hp := (norm_nonneg _).trans (one s left_mem_uIcc)
  have ep := (norm_nonneg _).trans (two s left_mem_uIcc)
  have mp : 0 ≤ F.M := F.pos
  obtain ⟨b,l,top⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    ((curve F x y z w).mono sub).norm
  let m := ‖four F x y z w b‖
  have mn : 0 ≤ m := norm_nonneg _
  have bound : m ≤ ((1+F.M)*m+F.M*H*E)*|t-s| := by
    have e := variation F x y z w hs (sub l)
    rw [init,sub_zero] at e
    apply le_trans _ (mul_le_mul_of_nonneg_left (Local.length_le l) (by positivity :
      0 ≤ (1+F.M)*m+F.M*H*E))
    change ‖four F x y z w b‖ ≤ _
    rw [e]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r i
    have j := uIcc_subset_uIcc_left l (uIoc_subset_uIcc i)
    exact (slope_max F x y z w r).trans (add_le_add
      (mul_le_mul_of_nonneg_left (top j) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (one r j) mp) (two r j)
        (norm_nonneg _) (by positivity)))
  exact (show ‖four F x y z w t‖ ≤ m from top right_mem_uIcc).trans
    (by linarith only [bound,mul_le_mul_of_nonneg_right small mn])

end
end CoulombR12.ShortFlow
