import CoulombR12.Exceptional.SmallU

/-! A tube about one fixed line. The proof integrates over the line
parameter and allows an arbitrary set of velocities inside the tube. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}

theorem tube_sweep {M : ℝ} {F : ℝ → R3} (c : Continuous F)
    (hp : 0 < p) (hu : p ≤ 1) (mn : 0 ≤ M)
    (lip : ∀ s t, dist (F s) (F t) ≤ |s-t|)
    (g : ∀ v ∈ S, ∃ s, |s| ≤ M+1 ∧ dist v (F s) ≤ p) :
    (velocities R).real S ≤ (M+2)*8*unitBallVolumeR3*p^2 := by
  let J := Icc (-(M+2)) (M+2)
  let ν := (volume : Measure ℝ).restrict J
  have : IsFiniteMeasure ν := by unfold ν J; infer_instance
  let E := {a : ℝ × R3 | dist a.2 (F a.1) ≤ 2*p}
  have m : MeasurableSet E :=
    measurableSet_le (continuous_snd.dist (c.comp continuous_fst)).measurable measurable_const
  have b : ∀ v ∈ S, 2*p ≤ ν.real ((fun t => (t,v)) ⁻¹' E) := by
    intro v hv
    obtain ⟨s,f,h⟩ := g v hv
    obtain ⟨lo,hi⟩ := abs_le.mp f
    have i : Icc (s-p) (s+p) ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
    have e : Icc (s-p) (s+p) ⊆ (fun t => (t,v)) ⁻¹' E := by
      rintro t ⟨a,b⟩
      change dist v (F t) ≤ 2*p
      have x := (lip s t).trans (abs_le.mpr ⟨by linarith,by linarith⟩ : |s-t| ≤ p)
      exact (dist_triangle _ (F s) _).trans ((add_le_add h x).trans_eq (two_mul _).symm)
    refine le_trans ?_ (measureReal_mono e)
    rw [show ν = volume.restrict J from rfl,measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr i,Real.volume_real_Icc]
    exact le_max_of_le_left (by linarith)
  have z := (occupancy_cost (ν:=velocities R) (ν₀:=ν)
    (m.preimage measurable_swap) (measure_ne_top _ _) (by positivity) b).2
  rw [Measure.measurePreserving_swap.measureReal_preimage m.nullMeasurableSet] at z
  have d : ∀ᵐ s ∂ν, fibre (velocities R) E s ≤ (2*p)^3*unitBallVolumeR3 := by
    apply Eventually.of_forall
    intro s
    change (volume.restrict (ball (0:R3) R)).real (closedBall (F s) (2*p)) ≤ _
    rw [measureReal_restrict_apply measurableSet_closedBall,
      ←volume_real_closedBall_R3 (F s) (by positivity : 0 ≤ 2*p)]
    exact measureReal_mono inter_subset_left (measure_closedBall_lt_top.ne)
  have l : ν.real univ = 2*(M+2) := by
    unfold ν J
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Icc,
      max_eq_left (by linarith)]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 2*p by positivity)
  have a := z.trans (fibre_bound m d)
  rw [l] at a
  exact a.trans_eq (by ring)

lemma tube_volume {M : ℝ} {u w : R3} (hp : 0 < p) (hu : p ≤ 1) (mn : 0 ≤ M)
    (ne : w ≠ 0) (g : ∀ v ∈ S, ‖u-v‖ ≤ M ∧ ∃ s : ℝ, ‖u-v + s • w‖ ≤ p) :
    (velocities R).real S ≤ (M+2)*8*unitBallVolumeR3*p^2 := by
  let e := ‖w‖⁻¹ • w
  have en : ‖e‖ = 1 := by
    rw [show e = ‖w‖⁻¹ • w from rfl,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  refine tube_sweep (F:=fun s : ℝ => u+s • e) (by fun_prop) hp hu mn ?_ ?_
  · intro s t
    rw [dist_eq_norm,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,en,mul_one]
  intro v hv
  obtain ⟨a,s,b⟩ := g v hv
  have h : (s*‖w‖) • e = s • w := by
    unfold e
    rw [smul_smul,mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr ne)]
  refine ⟨s*‖w‖,?_,?_⟩
  · rw [abs_mul,abs_norm,←Real.norm_eq_abs,←norm_smul]
    have q := norm_sub_le_norm_add (s • w) (u-v)
    rw [add_comm (s • w)] at q
    linarith
  rw [dist_comm,dist_eq_norm,h,show u+s • w-v=u-v+s • w by abel]
  exact b

end Exceptional
end
end CoulombR12
