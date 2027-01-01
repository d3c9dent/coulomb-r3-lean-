import CoulombR12.VelocityCap.Centered

/-! Rearrangement for the inverse velocity: the optimal factor 2π. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityCap
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {r : ℝ}

/-- Subtract the value on the boundary of the centered ball. Its
positive part is supported on that ball, up to the null singleton at zero. -/
theorem rearrange (p : 0 < r) (w : R3) :
    (∫ x in closedBall w r, ‖x‖⁻¹) ≤ (∫ x in closedBall (0:R3) r, ‖x‖⁻¹) := by
  let f := fun x : R3 => ‖x‖⁻¹ - r⁻¹
  let g := fun z : R3 => (closedBall z r).indicator f
  have a (z : R3) := (rough_ordinary_velocity_ball z p).1
  have b (z : R3) : IntegrableOn (fun _ : R3 => r⁻¹) (closedBall z r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have i (z : R3) : Integrable (g z) volume :=
    ((a z).sub (b z)).integrable_indicator measurableSet_closedBall
  have v (z : R3) : (∫ x, g z x) =
      (∫ x in closedBall z r, ‖x‖⁻¹) - r^3*unitBallVolumeR3*r⁻¹ := by
    dsimp only [g,f]
    rw [integral_indicator measurableSet_closedBall,integral_sub (a z) (b z),
      setIntegral_const,smul_eq_mul,volume_real_closedBall_R3 z p.le]
  have cmp : (∫ x, g w x) ≤ ∫ x, g 0 x := by
    apply integral_mono_ae (i w) (i 0)
    filter_upwards [(volume : Measure R3).ae_ne 0] with x hx
    by_cases u : x ∈ closedBall (0:R3) r
    · have h : ‖x‖ ≤ r := by simpa using u
      have j : 0 ≤ f x := sub_nonneg.mpr (inv_anti₀ (norm_pos_iff.mpr hx) h)
      dsimp only [g]
      rw [indicator_of_mem u]
      by_cases t : x ∈ closedBall w r
      · exact (indicator_of_mem t f).le
      rw [indicator_of_notMem t]
      exact j
    have h : r < ‖x‖ := by simpa using u
    have j : f x ≤ 0 := sub_nonpos.mpr (inv_anti₀ p h.le)
    dsimp only [g]
    rw [indicator_of_notMem u]
    by_cases t : x ∈ closedBall w r
    · rw [indicator_of_mem t]
      exact j
    exact (indicator_of_notMem t f).le
  rw [v,v] at cmp
  linarith only [cmp]

/-- Sharp version of passage:eq:cap, also valid for a closed velocity ball. -/
theorem closed (w : R3) (p : 0 ≤ r) :
    IntegrableOn (fun x : R3 => ‖x‖⁻¹) (closedBall w r) ∧
    (∫ x in closedBall w r, ‖x‖⁻¹) ≤ 2*Real.pi*r^2 := by
  obtain he|hp := p.eq_or_lt
  · subst r
    simp
  exact ⟨(rough_ordinary_velocity_ball w hp).1,(rearrange hp w).trans_eq (central p)⟩

theorem cap (w : R3) (p : 0 ≤ r) :
    (∫ x in ball w r, ‖x‖⁻¹) ≤ 2*Real.pi*r^2 := by
  have a := closed w p
  exact (setIntegral_mono_set a.1 (Eventually.of_forall fun x => inv_nonneg.mpr (norm_nonneg x))
    ball_subset_closedBall.eventuallySubset).trans a.2

end
end CoulombR12.VelocityCap
