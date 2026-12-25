import CoulombR3.Section2.TowerChain
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {T s t : ℝ} {f : ℝ → X → Y}

theorem joint (h : ∀ r ∈ Icc 0 T, J (n+1) D C (f r))
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry (fun r => fderiv ℝ (f r))) (Icc 0 T ×ˢ univ) :=
  Jet.jointD (le_max_left 1 (max C (C*D)))
    (fun r hr x => ((succ.mp (h r hr)).1 x).hasFDerivAt)
    (fun r hr x => ((succ.mp (h r hr)).2.1 x).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun r hr x y => ((succ.mp (h r hr)).2.2.lip x y).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))) hc

theorem integral (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (h : ∀ r ∈ Icc 0 T, J n D C (f r))
    (hc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    J n D (C*|t-s|) (fun x => ∫ r in s..t, f r x) := by
  have sub := uIcc_subset_Icc hs ht
  induction n generalizing Y C with
  | zero =>
    apply base.mpr
    intro x y
    have hi (z : X) : IntervalIntegrable (fun r => f r z) volume s t :=
      ContinuousOn.intervalIntegrable (hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr => ⟨sub hr,trivial⟩))
    rw [← intervalIntegral.integral_sub (hi x) (hi y),mul_right_comm C]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr => (h r (sub (uIoc_subset_uIcc hr))).lip x y)
  | succ n ih =>
    have j := joint h hc
    apply mk (Jet.integrateD hc (fun r hr x => ((succ.mp (h r hr)).1 x).hasFDerivAt)
      j (fun r hr => (succ.mp (h r hr)).2.1) hs ht)
    · exact fun x => intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr => (succ.mp (h r (sub (uIoc_subset_uIcc hr)))).2.1 x)
    rw [mul_right_comm C]
    exact ih (fun r hr => (succ.mp (h r hr)).2.2) j
end
end CoulombR3.Section2.Background.Picard.Tower
