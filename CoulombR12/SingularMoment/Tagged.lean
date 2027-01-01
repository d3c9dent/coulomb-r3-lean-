import CoulombR12.SingularMoment.Slices

/-! Initial acceleration has infinite second moment even for the actual C¹,¹ class. Adapted from ATG SingularityLower, Conditional and Tagged. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Section2.Particles
open CoulombR3.Section4.InitialWindow (rho)
open CoulombR3.Section4.Averages
open CoulombR12.Window (speed speed_nn speed_bound occupied rho_c1)
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace InnerProductSpace Interval ContDiff
variable {n k : ℕ} {r R b p s t u M : ℝ} {i j : Fin n}
    {x₀ y₀ v₀ w₀ : R3} {I : Datum} {z : PhasePoint}

open CoulombR3.Section4.Singularity (kernel_not_L2 forceAt force_meas square_infinite
  acceleration acceleration_m isolate)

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

lemma conditional_not_L2 (p : 0 < rho I.p x₀) (w : R3) (np : 0 < M) :
    ¬ MemLp (forceAt M x₀ w) 2 (phaseDensity I.p) := by
  intro a
  have := I.prob
  have c := (a.const_smul M).sub (memLp_const w)
  have e : (M • forceAt M x₀ w - fun _ => w) =
      (fun y : R3 => coulombK (x₀-y)) ∘ Prod.fst := by
    funext z
    rw [Pi.sub_apply,Pi.smul_apply,forceAt,smul_inv_smul₀ np.ne',add_sub_cancel_right]
    rfl
  rw [e] at c
  have m : Measurable (fun y : R3 => coulombK (x₀-y)) :=
    measurable_coulombK.comp (measurable_const.sub measurable_id)
  exact no_local_square p ((memLp_map_measure_iff m.aestronglyMeasurable
    measurable_fst.aemeasurable).mpr c)

theorem conditional_infinite (p : 0 < rho I.p x₀) (w : R3) (np : 0 < M) :
    (∫⁻ z, ENNReal.ofReal (‖forceAt M x₀ w z‖^2) ∂phaseDensity I.p) = ⊤ :=
  square_infinite (force_meas _ _ _) (conditional_not_L2 p w np)

lemma occupied_ae (I : Datum) : ∀ᵐ z ∂phaseDensity I.p, 0 < rho I.p z.1 := by
  rw [phaseDensity,ae_withDensity_iff I.c1.continuous.measurable.ennreal_ofReal]
  exact Eventually.of_forall fun z p => (density_pos I z.1).mpr
    ⟨z.2,ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr p)⟩

lemma tagged_succ (I : Datum) (i : Fin n) :
    ¬ MemLp (acceleration i.succ) 2 (copies (phaseDensity I.p) (n+1)) := by
  have := I.prob
  intro h
  have j := h.comp_measurePreserving (insert_law (phaseDensity I.p) n)
  have a := (memLp_two_iff_integrable_sq_norm j.aestronglyMeasurable).mp j
  have e := (measurePreserving_eval (fun _ : Fin n => phaseDensity I.p) i).quasiMeasurePreserving.ae
    (occupied_ae I)
  obtain ⟨x,c,p⟩ := (a.prod_left_ae.and e).exists
  simp only [comp_apply,isolate] at c
  exact conditional_not_L2 (I:=I) (x₀:=(x i).1) p (∑ j, coulombK (diff x i j))
    (show 0 < ((n+1:ℕ):ℝ) by positivity)
    ((memLp_two_iff_integrable_sq_norm (force_meas _ _ _).aestronglyMeasurable).mpr c)

lemma tagged (I : Datum) (hn : 2 ≤ n) (i : Fin n) :
    ¬ MemLp (acceleration i) 2 (copies (phaseDensity I.p) n) := by
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin n := ⟨0,by omega⟩
    let e := Equiv.swap i j.succ
    have := I.prob
    intro h
    have a := h.comp_measurePreserving (CoulombR3.Section4.Marginal.relabel_preserve (phaseDensity I.p) e)
    have eq : acceleration i ∘ CoulombR3.Section4.Marginal.relabel e = acceleration j.succ := by
      funext x
      simp only [comp_apply,acceleration,CoulombR3.Section4.Marginal.relabel_rhs,CoulombR3.Section4.Marginal.relabel,e,Equiv.swap_apply_left]
    rw [eq] at a
    exact tagged_succ I j a

/-- Infinite second moment for the actual uncut acceleration of each
particle at time zero, under the full iid law for any N ≥ 2. -/
theorem infinite_second_moment (I : Datum) (hn : 2 ≤ n) (i : Fin n) :
    (∫⁻ x, ENNReal.ofReal (‖(Particles.rhs x i).2‖^2) ∂copies (phaseDensity I.p) n) = ⊤ :=
  square_infinite (acceleration_m i) (tagged I hn i)

end
end CoulombR12.SingularMoment
