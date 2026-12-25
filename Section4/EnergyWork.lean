import CoulombR3.Section4.EnergyReciprocal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


abbrev DoublePhase := PhasePoint × PhasePoint

def fieldPower (B : ExtendedBackground) (t : ℝ) (z : PhasePoint) :=
  ⟪z.2,B.E t z.1⟫

def work (q : DoublePhase) := ⟪q.1.2,coulombK (q.1.1-q.2.1)⟫
def loss (q : DoublePhase) := -⟪q.1.2-q.2.2,coulombK (q.1.1-q.2.1)⟫

lemma work_m : Measurable work := by
  unfold work coulombK
  fun_prop

lemma loss_m : Measurable loss := by
  unfold loss coulombK
  fun_prop

lemma force_eq (z w : PhasePoint) :
    ‖coulombK (z.1-w.1)‖ = pairMoment 2 (z,w) := by
  rw [norm_coulombK,pairMoment,pe,Real.rpow_two,inv_pow]

lemma field_eq (ht : t ∈ Icc 0 B.T) (z : PhasePoint) :
    Integrable (fun w => coulombK (z.1-w.1)) (law B t) ∧
    (∫ w, coulombK (z.1-w.1) ∂law B t) = B.E t z.1 := by
  constructor
  · refine (per_site ht (p:=2) (by norm_num) (by norm_num) z).1.mono'
      (Background.km.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun w => (force_eq z w).le)
  rw [law,phaseDensity,integral_withDensity_eq_integral_toReal_smul
    (B.hf_meas t).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (B.hf_nonneg _ ht _)]
  exact (B.hE_self _ ht _).2.symm

lemma loss_eq (q : DoublePhase) : loss q = -(work q + work q.swap) := by
  have e := coulombK_neg (q.1.1 - q.2.1)
  rw [neg_sub] at e
  simp only [loss,work,Prod.fst_swap,Prod.snd_swap,e,inner_neg_right,inner_sub_left]
  ring

lemma work_bd (hz : ‖q.1‖ ≤ B.C0) : ‖work q‖ ≤ B.C0 * pairMoment 2 q := by
  apply (norm_inner_le_norm _ _).trans
  rw [force_eq q.1 q.2]
  exact mul_le_mul_of_nonneg_right ((norm_snd_le q.1).trans hz) (pair_nn ..)

lemma work_int (ht : t ∈ Icc 0 B.T) : Integrable work (twin B t) := by
  have h := (moment ht (p:=2) (by norm_num) (by norm_num)).1
  apply (h.const_mul B.C0).mono' work_m.aestronglyMeasurable
  have l : ∀ᵐ z ∂law B t, ‖z‖ ≤ B.C0 := supports ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae l] with q hq
  exact work_bd hq

lemma work_eq (ht : t ∈ Icc 0 B.T) :
    (∫ q, work q ∂twin B t) = ∫ z, fieldPower B t z ∂law B t := by
  have := prob ht
  rw [twin,integral_prod _ (work_int ht)]
  apply integral_congr_ae
  filter_upwards with z
  have e := field_eq ht z
  exact (integral_inner (𝕜:=ℝ) e.1 z.2).trans (congrArg (inner ℝ z.2) e.2)

lemma loss_int (ht : t ∈ Icc 0 B.T) : Integrable loss (twin B t) := by
  have := prob ht
  have v := work_int ht
  exact (v.add (v.swap)).neg.congr (Eventually.of_forall fun q => (loss_eq q).symm)

lemma loss_eq_field (ht : t ∈ Icc 0 B.T) :
    (∫ q, loss q ∂twin B t) = -2*(∫ z, fieldPower B t z ∂law B t) := by
  have := prob ht
  simp_rw [loss_eq]
  rw [integral_neg,integral_add (work_int ht)
    (show Integrable (fun q => work q.swap) (twin B t) from (work_int ht).swap),
    ← work_eq ht,twin,integral_prod_swap]
  ring

end
end CoulombR3.Section4.Energy
