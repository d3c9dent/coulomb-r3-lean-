import CoulombR12.ContactTube.Arc
import CoulombR12.Kernels.Single

/-! Independent characteristics. Evaluation of the speed and fixed-time volume factors from the original density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ContactTube
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open BlockVolume (Index date select)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Γ : ℝ → R3}
    {Y : ℝ → Ω → R3} {a T b C c M L R s t : ℝ} {F : FlowData a T}

open IntervalBackground (unitBallVolumeR3_pos volume_closedBall_R3)
variable (F)

lemma speed {x : PhasePoint} (hx : F.f 0 x ≠ 0)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (l : s ≤ t) :
    ‖(F.Φ t x).1 - (F.Φ s x).1‖ ≤ F.c₀*(t-s) := by
  have h (r : ℝ) (hr : r ∈ Icc s t) : ‖(F.Φ r x).2‖ ≤ F.c₀ := by
    have m : r ∈ Icc 0 T := Icc_subset_Icc hs.1 ht.2 hr
    have a := F.support r m (F.Φ r x) (by rw [F.conserved x m];exact hx)
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) a
  have j (u : ℝ) : IntervalIntegrable (fun r => (F.Φ r x).2) volume 0 u :=
    (F.curve x).snd.intervalIntegrable 0 u
  rw [← sub_sub_sub_cancel_right _ _ x.1,F.ode_pos ht,F.ode_pos hs,
    intervalIntegral.integral_interval_sub_left (j t) (j s),← abs_of_nonneg (sub_nonneg.mpr l)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => h r (by rw [← uIcc_of_le l];exact uIoc_subset_uIcc hr)

lemma fixed_time (ht : t ∈ Icc 0 T) (w : R3) (bp : 0 ≤ b) :
    phaseDensity (F.f 0) {x | ‖(F.Φ t x).1-w‖ ≤ b} ≤
      ENNReal.ofReal (Energy.densityCap F.extended * unitBallVolumeR3 * b^3) := by
  have a := Energy.space_le (B:=F.extended) ht (closedBall w b)
  change (Measure.map Prod.fst (phaseDensity (F.clippedDensity t))) (closedBall w b) ≤ _ at a
  rw [F.f_eq ht,← F.transport ht,Measure.map_apply measurable_fst measurableSet_closedBall,
    Measure.map_apply (show Measurable (F.Φ t) from F.base.hΦ_meas t) (measurable_fst measurableSet_closedBall),
    smul_apply,smul_eq_mul,volume_closedBall_R3 _ bp,
    ← ENNReal.ofReal_mul (Energy.cap_nn _),←mul_assoc] at a
  simpa only [preimage,mem_ofPred_eq,mem_closedBall,dist_eq_norm] using a

/-- Introduction, paragraph on tagged contacts. Γ is prescribed and
may have arbitrarily large speed. The only dependence on it is through
its length. The bound concerns an independently launched characteristic. -/
theorem prescribed (ac : AbsolutelyContinuousOnInterval Γ 0 T) (bp : 0 < b) :
    phaseDensity (F.f 0) {x | ∃ t ∈ Icc 0 T, ‖(F.Φ t x).1-Γ t‖ ≤ b} ≤
      ENNReal.ofReal (8*(Energy.densityCap F.extended*unitBallVolumeR3)*
        (b^3+b^2*(F.c₀*T+length Γ T))) := by
  let E := {x | F.f 0 x ≠ 0 ∧ ∃ t ∈ Icc 0 T, ‖(F.Φ t x).1-Γ t‖ ≤ b}
  have s : ∀ᵐ x ∂phaseDensity (F.f 0), F.f 0 x ≠ 0 := by
    rw [phaseDensity,ae_withDensity_iff (F.measurable_f F.origin).ennreal_ofReal]
    exact Eventually.of_forall fun x hx h => hx (by rw [h,ENNReal.ofReal_zero])
  have p : 0 ≤ Energy.densityCap F.extended * unitBallVolumeR3 :=
    mul_nonneg (Energy.cap_nn _) unitBallVolumeR3_pos.le
  refine le_trans (measure_mono_ae (t:=E) ?_) (sweep (Y:=fun t x => (F.Φ t x).1-Γ t)
    F.origin.2 bp p (scale ac (zero_le_one.trans F.hc₀)) ?_ (fun _ h => h.2)
    (fun t ht => fixed_time F ht (Γ t) (by positivity)))
  · filter_upwards [s] with x h
    exact fun hx => ⟨h,hx⟩
  intro x hx t ht u hu
  exact movement ac (y:=fun r => (F.Φ r x).1)
    (fun _ a _ b l => speed F hx.1 a b l) ht hu

end
end CoulombR12.ContactTube
