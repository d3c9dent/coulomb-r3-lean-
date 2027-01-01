import CoulombR12.ConjugateDetails.Shift

/-! Quadratic and cubic spatial remainders, from the integral equation across the time-zero interface. No time differentiability at zero is used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ConjugateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleVisit (coast gain gp travel_bound)
open ShortBranch (change place pin)
open ShortFlow (Step rate rate_nn)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t p q C L D : ℝ} {F : FlowData a T} {x y z w : PhasePoint}

open scoped Interval
open ShortFlow (path path_eq slope short)

lemma deviation (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x y : PhasePoint) (H : ℝ) (bound : ∀ r ∈ uIcc s t, ‖(path F x y r).1‖ ≤ H) :
    ‖(path F x y t).1 - (path F x y s).1 - (t-s) • (path F x y s).2‖ ≤
      F.M*H*|t-s|^2 := by
  have sub := uIcc_subset_Icc hs ht
  obtain ⟨hc,hi,he⟩ := short F x y
  have v (r : ℝ) (hr : r ∈ uIcc s t) :
      ‖(path F x y r).2 - (path F x y s).2‖ ≤ F.M*H*|t-s| := by
    have j := uIcc_subset_Icc hs (sub hr)
    let f := ContinuousLinearMap.snd ℝ R3 R3
    change ‖f (path F x y r-path F x y s)‖ ≤ _
    rw [he s hs r (sub hr),←f.intervalIntegral_comp_comm (hi.mono_set j).intervalIntegrable]
    have hn := (norm_nonneg _).trans (bound s left_mem_uIcc)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Local.length_le hr)
      (mul_nonneg (show 0 ≤ F.M from F.pos) hn))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    exact (F.field.value_lipschitz u (ShortFlow.phase F x u).1 (ShortFlow.phase F y u).1).trans
      (mul_le_mul_of_nonneg_left (bound u (uIcc_subset_uIcc_left hr (uIoc_subset_uIcc hu))) F.pos)
  let f := ContinuousLinearMap.fst ℝ R3 R3
  change ‖f (path F x y t - path F x y s) - (t-s) • (path F x y s).2‖ ≤ _
  rw [he s hs t ht,←f.intervalIntegral_comp_comm (hi.mono_set sub).intervalIntegrable,
    ←intervalIntegral.integral_const,←intervalIntegral.integral_sub
      (show IntervalIntegrable (fun r => f (ShortFlow.slope F x y r)) volume s t from
        (hc.snd.integrableOn_Icc.mono_set sub).intervalIntegrable) intervalIntegrable_const,
    sq,←mul_assoc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => v r (uIoc_subset_uIcc hr))

lemma ballistic (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x y : PhasePoint) :
    ‖(coast F t x-coast F t y).1 - (coast F s x-coast F s y).1 -
      (t-s) • (coast F s x-coast F s y).2‖ ≤
      F.M*(gain F*‖coast F s x-coast F s y‖)*|t-s|^2 := by
  rw [←path_eq F ht,←path_eq F hs]
  refine deviation F hs ht x y _ ?_
  intro r hr
  have j := uIcc_subset_Icc hs ht hr
  rw [path_eq F j,path_eq F hs]
  exact (norm_fst_le _).trans (travel_bound F hs j _ _)

lemma cubic (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x y : PhasePoint) (same : (coast F s x-coast F s y).1 = 0) :
    ‖(coast F t x-coast F t y).1 - (t-s) • (coast F s x-coast F s y).2‖ ≤
      F.M*(gain F*‖coast F s x-coast F s y‖)*|t-s|^3 := by
  have m (r : ℝ) (hr : r ∈ uIcc s t) :
      ‖(path F x y r).1‖ ≤ gain F*‖coast F s x-coast F s y‖*|t-s| := by
    have j := uIcc_subset_Icc hs ht hr
    have g := CycleVisit.travel F hs j x y
    rw [same,sub_zero] at g
    rw [path_eq F j]
    exact g.trans (mul_le_mul_of_nonneg_left (Local.length_le hr) (by positivity [gp F]))
  have h := deviation F hs ht x y _ m
  rw [path_eq F ht,path_eq F hs,same,sub_zero] at h
  exact h.trans_eq (by ring)

end
end CoulombR12.ConjugateDetails
