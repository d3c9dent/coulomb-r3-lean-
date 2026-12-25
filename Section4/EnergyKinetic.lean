import CoulombR3.Section4.EnergyPotential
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


def refKin (B : ExtendedBackground) (t : ℝ) (z : PhasePoint) := ke (B.Φ t z)
def refPower (B : ExtendedBackground) (t : ℝ) (z : PhasePoint) := fieldPower B t (B.Φ t z)

lemma ke_m : Measurable ke := by unfold ke;fun_prop

lemma power_m (G : Background.Solution a T) : Measurable (uncurry (refPower G.extended)) := by
  have m := G.extended.hΦ_joint
  have e : Measurable (uncurry G.extended.E) := G.field.measurable_value
  exact m.snd.inner (e.comp (measurable_fst.prodMk m.fst))

lemma kin_m (B : ExtendedBackground) : Measurable (uncurry (refKin B)) :=
  ke_m.comp B.hΦ_joint

lemma ke_nn (z : PhasePoint) : 0 ≤ ke z := by unfold ke;positivity

lemma ke_bound (h : ‖z‖ ≤ R) : |ke z| ≤ (1/2:ℝ)*R^2 := by
  rw [abs_of_nonneg (ke_nn _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le z).trans h) _)
    (by norm_num)

lemma field_bound (h : ‖z‖ ≤ B.C0) (t : ℝ) :
    |fieldPower B t z| ≤ B.C0*B.Emax :=
  (abs_real_inner_le_norm ..).trans
    (mul_le_mul ((norm_snd_le z).trans h) (B.hE_bound_global _ _) (norm_nonneg _)
      (zero_le_one.trans B.hC0))

lemma kin_law (ht : t ∈ Icc 0 B.T) : Integrable ke (law B t) := by
  have := prob ht
  exact Integrable.of_bound ke_m.aestronglyMeasurable ((1/2:ℝ)*B.C0^2)
    ((supports ht : ∀ᵐ z ∂law B t, ‖z‖ ≤ B.C0).mono fun z h => (Real.norm_eq_abs _).le.trans (ke_bound h))

lemma ref_int (ht : t ∈ Icc 0 B.T) : Integrable (refKin B t) (law B 0) :=
  ((law_flow ht).integrable_comp ke_m.aestronglyMeasurable).mpr (kin_law ht)

lemma power_fibre (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    Integrable (refPower G.extended t) (law G.extended 0) := by
  let B := G.extended
  have := prob (origin B)
  apply Integrable.of_bound ((power_m G).comp measurable_prodMk_left).aestronglyMeasurable
    (B.C0*B.Emax)
  exact (flow_ae (B:=B) ht).mono fun z h =>
    (Real.norm_eq_abs _).le.trans (field_bound (B:=B) h t)

lemma power_int (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    Integrable (uncurry (refPower G.extended))
      ((volume.restrict (Icc 0 t)).prod (law G.extended 0)) := by
  let B := G.extended
  have := prob (origin B)
  have z (u) (hu : u ∈ Icc 0 t) : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  apply over_time (power_m G) (fun u hu => power_fibre G (z u hu)) (C:=B.C0*B.Emax)
  intro u hu
  refine (integral_mono_ae (power_fibre G (z u hu)).norm (integrable_const (B.C0*B.Emax))
    ?_).trans_eq (by simp)
  exact (flow_ae (B:=B) (z u hu)).mono fun _ h =>
    (Real.norm_eq_abs _).le.trans (field_bound (B:=B) h u)

lemma kinetic_path (G : Background.Solution a T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    refKin G.extended t z - ke z = ∫ u in (0:ℝ)..t, refPower G.extended u z := by
  have e : refKin G.extended 0 z = ke z :=
    congrArg ke ((G.eval G.origin z).trans (G.U.initial G.origin z))
  have g (u) (hu : u ∈ Icc 0 t) : refPower G.extended u z = ⟪(G.Φ u z).2,G.E u (G.Φ u z).1⟫ :=
    congrArg (inner ℝ _) (G.e_eq ⟨hu.1,hu.2.trans ht.2⟩ _)
  have c : ContinuousOn (fun u => refPower G.extended u z) (Icc 0 t) :=
    (G.tangent z).fst.inner (G.tangent z).snd |>.mono (Icc_subset_Icc_right ht.2)
      |>.congr g
  rw [←e]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (show ContinuousOn (fun s => ke (G.Φ s z)) (Icc 0 t) from
      ((continuous_const.mul ((G.curve z).snd.norm.pow 2)).continuousOn)) ?_
    (c.intervalIntegrable_of_Icc ht.1)
  intro u hu
  rw [g u (Ioo_subset_Icc_self hu)]
  exact Anchor.kinetic ((ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _
    (G.velocity z ⟨hu.1,hu.2.trans_le ht.2⟩))

end
end CoulombR3.Section4.Energy
