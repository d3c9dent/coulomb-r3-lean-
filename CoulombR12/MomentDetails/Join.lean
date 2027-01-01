import CoulombR12.MomentDetails.Data

/-! Glue two one-sided estimates to control the full supremum and the full integral, each counted over its actual domain. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.MomentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {x v g F : ℝ → R3} {w : ℝ → ℝ} {a b t s c d u C E B H : ℝ}

def Control (v F : ℝ → R3) (a b H : ℝ) :=
  (∀ t ∈ Icc a b, ‖v t‖ ≤ H) ∧ (∫ t in a..b, ‖F t‖) ≤ H

theorem Control.mono (q : Control v F a b H) (h : H ≤ C) :
    Control v F a b C := ⟨fun t ht => (q.1 t ht).trans h,q.2.trans h⟩

theorem join (h : Data x v g F w a b s)
    (u : Control v F a s H) (z : Control v F s b H) : total v F a b ≤ 3*H := by
  have e := h.anchor
  have l : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le e.1,uIcc_of_le (e.1.trans e.2)]
    exact Icc_subset_Icc_right e.2
  have r : uIcc s b ⊆ uIcc a b := by
    rw [uIcc_of_le e.2,uIcc_of_le (e.1.trans e.2)]
    exact Icc_subset_Icc_left e.1
  unfold total
  rw [←intervalIntegral.integral_add_adjacent_intervals ((force h).norm.mono_set l)
    ((force h).norm.mono_set r)]
  have a₀ : sSup ((fun t => ‖v t‖) '' Icc a b) ≤ H := by
    refine csSup_le ⟨_,s,e,rfl⟩ ?_
    rintro _ ⟨t,⟨a,b⟩,rfl⟩
    rcases le_total t s with l|r
    · exact u.1 t ⟨a,l⟩
    exact z.1 t ⟨r,b⟩
  exact (add_le_add a₀ (add_le_add u.2 z.2)).trans_eq (by ring)

theorem smaller (h : Data x v g F w a b s) (u : a ≤ c) (v : c ≤ d) (l : d ≤ b) (r : ℝ) :
    (∫ t in c..d, w t) ≤ (∫ t in a..b, w t) ∧ moment w c d r ≤ moment w a b r := by
  have m : IntervalIntegrable (fun t => |t-r| * w t) volume a b :=
    h.integ.continuousOn_mul (continuousOn_id.sub continuousOn_const).abs
  have z : 0 ≤ᵐ[volume.restrict (Ioc a b)] w :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h.nonneg _ (Ioc_subset_Icc_self ht)
  exact ⟨intervalIntegral.integral_mono_interval u v l z h.integ,
    intervalIntegral.integral_mono_interval u v l
      (z.mono fun t ht => mul_nonneg (abs_nonneg _) ht) m⟩

end
end CoulombR12.MomentDetails
