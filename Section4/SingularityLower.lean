import CoulombR3.Section4.SingularityThreshold
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Singularity
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard InitialWindow Metric Warm Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {x₀ y₀ p₀ q₀ u₀ v₀ : R3} {i j' : Fin n}
  {γ : ℝ} {M : ℝ} {ρ : Measure PhasePoint}


lemma kernel_not_L2 (hr : 0 < r) :
    ¬ MemLp coulombK 2 (volume.restrict (Metric.ball 0 r)) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_coulombK.aestronglyMeasurable]
  have f := mt (kernel_power 2 hr).mp (by norm_num)
  simpa only [Real.rpow_two,IntegrableOn] using f

lemma mass_lower (p : 0 < rho I.p x₀) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ENNReal.ofReal c • volume.restrict (Metric.ball x₀ r) ≤ position I := by
  obtain ⟨r,a,w⟩ := Metric.eventually_nhds_iff.mp
    ((density_cont I).continuousAt.eventually (lt_mem_nhds (half_lt_self p)))
  refine ⟨r,_,a,half_pos p,Measure.le_iff.mpr fun s m => ?_⟩
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply m,
    position_eq,withDensity_apply _ m,← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono
    (show s ∩ Metric.ball x₀ r ⊆ s from inter_subset_left) le_rfl) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (m.inter measurableSet_ball)] with y hy
  exact ENNReal.ofReal_le_ofReal (w hy.2).le

lemma no_local_square (p : 0 < rho I.p x₀) :
    ¬ MemLp (fun y => coulombK (x₀-y)) 2 (position I) := by
  intro k
  obtain ⟨r,c,rp,cp,m⟩ := mass_lower p
  have a := (k.mono_measure m).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr cp).ne')
  rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr cp).ne'
    ENNReal.ofReal_ne_top,one_smul] at a
  have h := (Measure.measurePreserving_sub_left (volume : Measure R3) x₀).restrict_preimage
    (measurableSet_ball (x:=x₀) (ε:=r))
  have e : (fun y : R3 => x₀-y) ⁻¹' Metric.ball x₀ r = Metric.ball 0 r := by
    ext y
    simp [Metric.mem_ball,dist_eq_norm]
  rw [e] at h
  have b := a.comp_measurePreserving h
  simp only [comp_def,sub_sub_cancel] at b
  exact kernel_not_L2 rp b

end
end CoulombR3.Section4.Singularity
