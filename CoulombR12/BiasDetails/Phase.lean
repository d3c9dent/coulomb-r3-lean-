import CoulombR12.BiasDetails.Deletion

/-! Fubini over the velocity support and the R squared bound on the full vector discrepancy at fixed time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BiasDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b d : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

def price (B : VlasovBackground) : ℝ :=
  (64*unitBallVolumeR3*B.Cf)*((B.C0^3+64)*unitBallVolumeR3)

theorem price_nn (B : VlasovBackground) : 0 ≤ price B := by
  have a : 0 ≤ B.C0 := zero_le_one.trans B.hC0
  have b := B.hCf
  have c := unitBallVolumeR3_nonneg
  unfold price
  positivity

theorem phase (ht : t ∈ Icc 0 B.T) (X V : ℝ → R3) (rp : 0 < R) :
    ‖(∫ z, CharacteristicSample.probeFieldCutIntegrandPhase X V R t z ∂phaseDensity (B.f t)) -
      B.E t (X t)‖ ≤ price B * R^2 := by
  rw [deletion ht,norm_neg]
  let x := X t
  let v := V t
  let F := deleted B t R x v
  let c := 64 * unitBallVolumeR3 * B.Cf
  have cn : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) unitBallVolumeR3_nonneg) B.hCf.le
  have j : Integrable F ((volume : Measure R3).prod volume) := by
    rw [←Measure.volume_eq_prod]
    exact (B.hE_self t ht x).1.indicator (borel _ _ _)
  obtain ⟨g,u⟩ := velocity B.C0 (zero_le_one.trans B.hC0) v
  change ‖∫ z : R3 × R3, F z‖ ≤ _
  rw [Measure.volume_eq_prod,integral_prod_symm _ j]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae j.integral_prod_right.norm (g.const_mul (c*R^2)) ?_).trans ?_
  · filter_upwards [Measure.ae_ne volume v] with w ne
    change ‖∫ y : R3, F (y,w)‖ ≤ c*R^2 * dominator B.C0 v w
    by_cases l : w ∈ closedBall (0:R3) B.C0
    · let d := R / min 1 (max (Real.sqrt R) ‖v-w‖)
      have p : 0 < d := by dsimp [d]; positivity
      have eq : (fun y => F (y,w)) = (inside x d).indicator (fun y => B.f t (y,w) • coulombK (x-y)) := by
        funext y
        by_cases e : ‖x-y‖ < R / min 1 (max (Real.sqrt R) ‖v-w‖) <;> simp [F,deleted,omitted,inside,Set.indicator,e,d]
      rw [eq,integral_indicator (measurable_inside _ _),mul_assoc]
      exact (slice ht x w p).trans (mul_le_mul_of_nonneg_left (dominates rp ne l) cn)
    have z : ∀ y, B.f t (y,w) = 0 := by
      intro y
      by_contra h
      have s := B.hf_support t ht (y,w) h
      exact l (by rw [mem_closedBall,dist_zero_right]; exact (le_add_of_nonneg_left (norm_nonneg _)).trans s)
    have eq : (fun y => F (y,w)) = (fun _ => (0:R3)) := by
      funext y
      simp [F,deleted,Set.indicator,z]
    rw [eq,integral_zero,norm_zero]
    exact mul_nonneg (mul_nonneg cn (sq_nonneg _)) (positive ..)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left u (mul_nonneg cn (sq_nonneg _))).trans_eq
    (by unfold price; dsimp [c]; ring)

end
end CoulombR12.BiasDetails
