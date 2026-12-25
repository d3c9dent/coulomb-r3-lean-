import CoulombR3.Section4.WarmSymmetry
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


def conditional (I : Initial) (x v : R3) := I.p (x,v) / rho I.p x

lemma slice_cont (I : Initial) (x : R3) : Continuous (fun v : R3 => I.p (x,v)) :=
  I.smooth.continuous.comp (continuous_const.prodMk continuous_id)

lemma slice_compact (I : Initial) (x : R3) : HasCompactSupport (fun v : R3 => I.p (x,v)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (speed I))
    (fun _ hv => mem_closedBall_zero_iff.mpr (speed_bound (I:=I) (z:=(x,_)) hv))

lemma slice_int (I : Initial) (x : R3) : Integrable (fun v : R3 => I.p (x,v)) :=
  (slice_cont I x).integrable_of_hasCompactSupport (slice_compact I x)

lemma density_cont (I : Initial) : Continuous (rho I.p) := by
  rw [← I.solution_initial]
  exact (rho_c1 I.solution (show (0:ℝ) ∈ Icc 0 I.time from ⟨le_rfl,I.positive.le⟩)).continuous

lemma density_nn (I : Initial) (x : R3) : 0 ≤ rho I.p x :=
  integral_nonneg (fun _ => I.nn _)

lemma density_pos (I : Initial) (x : R3) :
    0 < rho I.p x ↔ ∃ v : R3, 0 < I.p (x,v) := by
  constructor
  · intro p
    by_contra! h
    have a (v : R3) := le_antisymm (h v) (I.nn _)
    simp only [rho,a,integral_zero,lt_self_iff_false] at p
  · rintro ⟨v,p⟩
    exact (slice_cont I x).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (slice_compact I x) (fun _ => I.nn _) (x:=v) p.ne'

lemma factorization (I : Initial) (x v : R3) : I.p (x,v) = rho I.p x * conditional I x v := by
  by_cases p : 0 < rho I.p x
  · exact (mul_div_cancel₀ _ p.ne').symm
  · have e := le_antisymm (not_lt.mp p) (density_nn I x)
    have q : ¬ 0 < I.p (x,v) := fun h => p ((density_pos I x).mpr ⟨v,h⟩)
    rw [e,zero_mul]
    exact le_antisymm (not_lt.mp q) (I.nn _)

lemma conditional_cont (I : Initial) (x : R3) : Continuous (conditional I x) :=
  (slice_cont I x).div_const _

lemma conditional_nn (I : Initial) (x v : R3) : 0 ≤ conditional I x v :=
  div_nonneg (I.nn _) (density_nn _ _)

lemma conditional_mass (I : Initial) (h : 0 < rho I.p x₀) :
    (∫ v, conditional I x₀ v) = 1 := by
  unfold conditional
  rw [integral_div]
  exact div_self h.ne'

/-- The conditional density has a strictly positive lower bound on
some open velocity ball at every occupied spatial point. -/
theorem open_ball (I : Initial) (h : 0 < rho I.p x₀) :
    ∃ v : R3, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ w ∈ Metric.ball v r, c < conditional I x₀ w := by
  obtain ⟨v,p⟩ := (density_pos I x₀).mp h
  have q : 0 < conditional I x₀ v := div_pos p h
  obtain ⟨r,rp,a⟩ := Metric.eventually_nhds_iff.mp
    ((conditional_cont I x₀).continuousAt.eventually (lt_mem_nhds (half_lt_self q)))
  exact ⟨v,r,_,rp,half_pos q,fun _ w => a w⟩

end
end CoulombR3.Section4.Warm
