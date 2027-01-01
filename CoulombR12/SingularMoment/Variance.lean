import CoulombR12.SingularMoment.Velocity

/-! The exact infimum over all measurable velocity fields at the initial regularity of R12. Based on ATG WarmLoss and WarmTheorem. -/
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

def penalty (I : Datum) (W : R3 → R3) (z : PhasePoint) :=
  I.p z * ‖z.2-W z.1‖^2

def loss (I : Datum) (W : R3 → R3) :=
  ∫⁻ z, ENNReal.ofReal (penalty I W z)

variable {W₀ : R3 → R3}

lemma penalty_nn (I : Datum) (W : R3 → R3) (z : PhasePoint) : 0 ≤ penalty I W z :=
  mul_nonneg (I.nn z) (sq_nonneg _)

lemma penalty_meas (I : Datum) (m : Measurable W₀) : Measurable (penalty I W₀) :=
  I.c1.continuous.measurable.mul
    ((measurable_snd.sub (m.comp measurable_fst)).norm.pow_const 2)

lemma penalty_center (I : Datum) : Integrable (penalty I (center I)) := by
  have v := speed_nn I
  have i := I.c1.continuous.integrable_of_hasCompactSupport (μ:=volume) I.compact
  refine (i.mul_const ((2*speed I)^2)).mono'
    (penalty_meas I (center_meas I)).aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (penalty_nn I _ _),penalty]
  by_cases h : I.p z = 0
  · rw [h,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (I.nn z)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (speed_bound h) (center_bound _ _))

lemma loss_integral (I : Datum) (a : Integrable (penalty I W₀)) :
    loss I W₀ = ENNReal.ofReal (∫ z, penalty I W₀ z) :=
  (ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall (penalty_nn I W₀))).symm

lemma mean_square (I : Datum) (m : Measurable W₀) :
    loss I W₀ = ∫⁻ z, ENNReal.ofReal (‖z.2-W₀ z.1‖^2) ∂phaseDensity I.p := by
  rw [phaseDensity,lintegral_withDensity_eq_lintegral_mul _
    (g:=fun z : PhasePoint => ENNReal.ofReal (‖z.2-W₀ z.1‖^2)) I.c1.continuous.measurable.ennreal_ofReal
    ((measurable_snd.sub (m.comp measurable_fst)).norm.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro z
  exact ENNReal.ofReal_mul (I.nn z)

lemma loss_slices (I : Datum) (m : Measurable W₀) :
    loss I W₀ = ∫⁻ x, ENNReal.ofReal (localCost I x (W₀ x)) := by
  rw [loss,Measure.volume_eq_prod R3 R3,lintegral_prod _
    (penalty_meas I m).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  exact (ofReal_integral_eq_lintegral_ofReal (cost_int I x (W₀ x))
    (Eventually.of_forall fun v => penalty_nn I W₀ (x,v))).symm

lemma loss_ge (I : Datum) (m : Measurable W₀) : loss I (center I) ≤ loss I W₀ := by
  rw [loss_slices I (center_meas I),loss_slices I m]
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  rw [variance I x (W₀ x)]
  exact le_add_of_nonneg_right (mul_nonneg (density_nn I x) (sq_nonneg _))

lemma occupied_volume (I : Datum) : 0 < volume {x | 0 < rho I.p x} := by
  obtain ⟨⟨x,v⟩,p⟩ := occupied I
  apply (isOpen_lt continuous_const (density_cont I)).measure_pos volume
  exact ⟨x,(density_pos I x).mpr ⟨v,lt_of_le_of_ne (I.nn _) (Ne.symm p)⟩⟩

lemma variance_positive (I : Datum) : 0 < ∫ z, penalty I (center I) z := by
  have i := penalty_center I
  rw [Measure.volume_eq_prod R3 R3] at i ⊢
  rw [integral_prod _ i,integral_pos_iff_support_of_nonneg
    (fun x => integral_nonneg fun v => penalty_nn I (center I) (x,v)) i.integral_prod_left]
  apply lt_of_lt_of_le (occupied_volume I) (measure_mono ?_)
  exact fun x h => (strict_local I x (center I x) h).ne'

/-- All measurable velocity fields are allowed, including those of
infinite quadratic cost. The minimum is attained, finite and positive. -/
theorem irreducible (I : Datum) :
    (⨅ W : R3 → R3, ⨅ _ : Measurable W, loss I W) = loss I (center I) ∧
    loss I (center I) = ENNReal.ofReal (∫ z, I.p z * ‖z.2-center I z.1‖^2) ∧
    0 < loss I (center I) ∧ loss I (center I) < ⊤ := by
  have l := loss_integral I (penalty_center I)
  refine ⟨le_antisymm (iInf₂_le (center I) (center_meas I))
    (le_iInf₂ fun _ m => loss_ge I m),l,?_,?_⟩
  · rw [l]
    exact ENNReal.ofReal_pos.mpr (variance_positive I)
  · rw [l]
    exact ENNReal.ofReal_lt_top

end
end CoulombR12.SingularMoment
