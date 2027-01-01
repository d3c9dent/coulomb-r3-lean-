import CoulombR12.BiasDetails.Velocity

/-! Exact identification of the discrepancy as the field restricted to the open omitted ball. -/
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

def omitted (x v : R3) (R : ℝ) : Set PhasePoint :=
  {z | ‖x-z.1‖ < R / min 1 (max (Real.sqrt R) ‖v-z.2‖)}

theorem borel (x v : R3) (R : ℝ) : MeasurableSet (omitted x v R) := by
  have z : Measurable (fun z : PhasePoint => min (1:ℝ) (max (Real.sqrt R) ‖v-z.2‖)) := by fun_prop
  exact measurableSet_lt (measurable_const.sub measurable_fst).norm
    ((measurable_const (a:=R)).div z)

def deleted (B : VlasovBackground) (t R : ℝ) (x v : R3) : PhasePoint → R3 :=
  (omitted x v R).indicator (fun z => B.f t z • coulombK (x-z.1))

theorem deletion (ht : t ∈ Icc 0 B.T) (X V : ℝ → R3) (R : ℝ) :
    (∫ z, CharacteristicSample.probeFieldCutIntegrandPhase X V R t z ∂phaseDensity (B.f t)) -
      B.E t (X t) = -(∫ z, deleted B t R (X t) (V t) z) := by
  obtain ⟨i,e⟩ := B.hE_self t ht (X t)
  have c : (fun z => B.f t z • CharacteristicSample.probeFieldCutIntegrandPhase X V R t z) =
      (omitted (X t) (V t) R)ᶜ.indicator (fun z => B.f t z • coulombK (X t-z.1)) := by
    funext z
    by_cases h : R / min 1 (max (Real.sqrt R) ‖V t-z.2‖) ≤ ‖X t-z.1‖
    · simp [CharacteristicSample.probeFieldCutIntegrandPhase,probeR,probeD,probeB,
        Set.indicator,omitted,h,not_lt.mpr h]
    simp [CharacteristicSample.probeFieldCutIntegrandPhase,probeR,probeD,probeB,
      Set.indicator,omitted,h,lt_of_not_ge h]
  unfold phaseDensity
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (B.f t z))
    (ENNReal.measurable_ofReal.comp (B.hf_meas t)) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun z => ENNReal.toReal_ofReal (B.hf_nonneg t ht z)]
  rw [c,e,← integral_sub (i.indicator (borel _ _ R).compl) i,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases h : z ∈ omitted (X t) (V t) R <;> simp [deleted,h]

end
end CoulombR12.BiasDetails
