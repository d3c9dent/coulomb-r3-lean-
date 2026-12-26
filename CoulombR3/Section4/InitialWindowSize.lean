import CoulombR3.Section4.InitialWindowEuclidean
import CoulombR3.Section4.InitialWindowVolume
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


def height (I : Initial) := ⨆ z, I.p z
def grad (I : Initial) := ⨆ z, dn (fderiv ℝ I.p z)
def speed (I : Initial) := sSup ((fun z : PhasePoint => ‖z.2‖) '' tsupport I.p)

lemma occupied (I : Initial) : ∃ z, I.p z ≠ 0 := by
  by_contra! h
  have := I.prob
  have e : phaseDensity I.p univ = 1 := measure_univ
  simp [phaseDensity,h] at e

lemma in_support (h : I.p z ≠ 0) : z ∈ tsupport I.p :=
  subset_closure (show z ∈ Function.support I.p from h)

lemma outside (I : Initial) : ∃ z, I.p z = 0 := by
  by_contra! h
  have t : IsCompact (tsupport I.p) := I.compact
  rw [eq_univ_of_forall (fun z => in_support (h z))] at t
  exact noncompact_univ _ t

lemma height_bound (I : Initial) (z : PhasePoint) : I.p z ≤ height I := by
  obtain ⟨C,h⟩ := compact_bound I.compact I.smooth.continuous
  exact le_ciSup (show BddAbove (range I.p) from
    ⟨C,by rintro _ ⟨y,rfl⟩; exact (le_abs_self _).trans (h y)⟩) z

lemma height_pos (I : Initial) : 0 < height I := by
  obtain ⟨z,h⟩ := occupied I
  exact (lt_of_le_of_ne (I.nn _) h.symm).trans_le (height_bound I z)

lemma grad_bound (I : Initial) (z : PhasePoint) : dn (fderiv ℝ I.p z) ≤ grad I := by
  obtain ⟨C,h⟩ := compact_bound (I.compact.fderiv ℝ) (I.smooth.continuous_fderiv (by simp))
  exact le_ciSup (show BddAbove (range fun z => dn (fderiv ℝ I.p z)) from
    ⟨C,by rintro _ ⟨y,rfl⟩; exact (dn_le _).trans (h y)⟩) z

lemma initial_slope (I : Initial) : Slope I.p (grad I) :=
  slope_of_grad (fun z => (I.smooth.differentiable (by simp) z).hasFDerivAt) (grad_bound I)

lemma grad_pos (I : Initial) : 0 < grad I := by
  obtain ⟨z,hz⟩ := occupied I
  obtain ⟨w,hw⟩ := outside I
  have h := initial_slope I z w
  rw [hw,sub_zero] at h
  exact pos_of_mul_pos_left ((norm_pos_iff.mpr hz).trans_le h) (norm_nonneg _)

lemma speed_max (I : Initial) :
    ∃ z ∈ tsupport I.p, ‖z.2‖ = speed I ∧ ∀ w ∈ tsupport I.p, ‖w.2‖ ≤ speed I := by
  obtain ⟨u,hu⟩ := occupied I
  have t : IsCompact (tsupport I.p) := I.compact
  obtain ⟨z,hz,m⟩ := t.exists_isMaxOn ⟨u,in_support hu⟩ continuous_snd.norm.continuousOn
  have ma : IsGreatest ((fun z : PhasePoint => ‖z.2‖) '' tsupport I.p) ‖z.2‖ :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact m hw⟩
  exact ⟨z,hz,ma.csSup_eq.symm,fun w h => (ma.2 ⟨w,h,rfl⟩).trans_eq ma.csSup_eq.symm⟩

lemma speed_bound (h : I.p z ≠ 0) : ‖z.2‖ ≤ speed I := by
  obtain ⟨_,_,_,a⟩ := speed_max I
  exact a _ (in_support h)

lemma speed_nn (I : Initial) : 0 ≤ speed I := by
  obtain ⟨z,hz⟩ := occupied I
  exact (norm_nonneg _).trans (speed_bound hz)

end
end CoulombR3.Section4.InitialWindow
