import CoulombR12.Returns.Flights

/-! The time moment gained at a pinned observation, Introduction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntroChain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {T s t : ℝ}

/-- A pinned relative position trades a derivative mass for its first
absolute time moment. Here X and V are the differences of the two
position and velocity variations on the selected edge. -/
theorem gap_moment {X V : ℝ → R3} {k : ℝ → ℝ} (hs : s ∈ Icc 0 T)
    (zero : X s = 0) (dx : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (V t) (Icc 0 T) t)
    (cv : ContinuousOn V (Icc 0 T)) (ki : IntegrableOn k (Icc 0 T))
    (kn : ∀ t ∈ Icc 0 T, 0 ≤ k t) :
    (∫ t in Icc 0 T, k t * ‖X t‖) ≤
      bulkSupOn (fun t => ‖V t‖) T * ∫ t in Icc 0 T, |t-s| * k t := by
  let C := bulkSupOn (fun t => ‖V t‖) T
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖V t‖ ≤ C :=
    le_csSup (isCompact_Icc.bddAbove_image cv.norm) ⟨t,ht,rfl⟩
  have cx : ContinuousOn X (Icc 0 T) := fun u hu => (dx u hu).continuousWithinAt
  have a : IntegrableOn (fun t => k t * ‖X t‖) (Icc 0 T) := by
    simpa only [mul_comm] using ki.continuousOn_mul cx.norm isCompact_Icc
  have b : IntegrableOn (fun t => |t-s| * k t) (Icc 0 T) :=
    ki.continuousOn_mul (by fun_prop) isCompact_Icc
  rw [← integral_const_mul]
  apply setIntegral_mono_on a (b.const_mul C) measurableSet_Icc
  intro t ht
  have l := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le dx bound hs ht
  rw [zero,sub_zero,Real.norm_eq_abs] at l
  exact (mul_le_mul_of_nonneg_left l (kn _ ht)).trans_eq
    (show k t * (C * |t-s|) = C * (|t-s| * k t) by ring)

end
end CoulombR12.IntroChain
