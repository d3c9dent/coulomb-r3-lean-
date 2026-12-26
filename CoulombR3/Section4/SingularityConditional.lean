import CoulombR3.Section4.SingularityLower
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


/-- A single remaining random phase, after fixing all the others. -/
def forceAt (N : ℝ) (x w : R3) (z : PhasePoint) :=
  N⁻¹ • (coulombK (x-z.1) + w)

lemma force_meas (N : ℝ) (x w : R3) : Measurable (forceAt N x w) :=
  (measurable_const (a:=N⁻¹)).smul
    ((measurable_coulombK.comp ((measurable_const (a:=x)).sub measurable_fst)).add (measurable_const (a:=w)))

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

lemma square_infinite {f : X → R3} (m : Measurable f) (u : ¬ MemLp f 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ⊤ := by
  apply eq_top_iff.mpr
  by_contra! a
  refine u ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
    ⟨(m.norm.pow_const 2).aestronglyMeasurable,?_⟩)
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).mpr a

theorem conditional_infinite (p : 0 < rho I.p x₀) (w : R3) (np : 0 < M) :
    (∫⁻ z, ENNReal.ofReal (‖forceAt M x₀ w z‖^2) ∂phaseDensity I.p) = ⊤ :=
  square_infinite (force_meas _ _ _) (conditional_not_L2 p w np)

lemma occupied_ae (I : Initial) : ∀ᵐ z ∂phaseDensity I.p, 0 < rho I.p z.1 := by
  rw [phaseDensity,ae_withDensity_iff I.smooth.continuous.measurable.ennreal_ofReal]
  exact Eventually.of_forall fun z p => (density_pos I z.1).mpr
    ⟨z.2,ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr p)⟩

end
end CoulombR3.Section4.Singularity
