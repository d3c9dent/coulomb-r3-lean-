import CoulombR3.Section4.WarmTheorem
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


lemma radial_test (hr : 0 < r) (p : ℝ) :
    IntegrableOn (fun x : R3 => ‖x‖ ^ p) (Metric.ball 0 r) ↔ -3 < p := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure R3) (f:=fun t : ℝ => t^p),
    show Module.finrank ℝ R3 = 3 by simp [R3] ]
  have c : EqOn (fun y : ℝ => y^(3-1:ℕ) • y^p) (fun y => y^((2:ℝ)+p)) (Ioo 0 r) := by
    intro y hy
    dsimp only
    rw [smul_eq_mul,Real.rpow_add hy.1]
    norm_num
  rw [integrableOn_congr_fun c measurableSet_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

lemma kernel_rpow (x : R3) (p : ℝ) : ‖coulombK x‖^p = ‖x‖^(-(2*p)) := by
  rw [norm_coulombK,Real.inv_rpow (sq_nonneg _),Real.rpow_neg (norm_nonneg _),
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

lemma kernel_power (p : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : R3 => ‖coulombK x‖ ^ p) (Metric.ball 0 r) ↔ p < 3/2 := by
  simp_rw [kernel_rpow]
  rw [radial_test hr]
  constructor <;> intro h <;> linarith

theorem local_Lp (hp : 0 < p) :
    (∀ K : Set R3, IsCompact K → MemLp coulombK (ENNReal.ofReal p) (volume.restrict K))
      ↔ p < 3/2 := by
  have e (K : Set R3) : MemLp coulombK (ENNReal.ofReal p) (volume.restrict K) ↔
      IntegrableOn (fun x : R3 => ‖coulombK x‖^p) K := by
    rw [← integrable_norm_rpow_iff measurable_coulombK.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
    rfl
  simp_rw [e]
  constructor
  · intro u
    exact (kernel_power p zero_lt_one).mp
      ((u _ (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall)
  · intro l K hK
    obtain ⟨R,hR,b⟩ := hK.isBounded.exists_pos_norm_lt
    exact ((kernel_power p hR).mpr l).mono_set (fun x hx => mem_ball_zero_iff.mpr (b x hx))

lemma criterion (d : 0 < 3+2*γ) (c : γ < (19-Real.sqrt 265)/16) :
    (3:ℝ)/2 < 6/(3+2*γ) := by
  have a : 11 < Real.sqrt 265 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [lt_div_iff₀ d]
  linarith

end
end CoulombR3.Section4.Singularity
