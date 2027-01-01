import CoulombR3.Section4.UnitsFraction
import CoulombR12.Convergence.Theorem

/-! C¹,¹ change of time units for the continuum solution and the field budget. -/

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section4
namespace CoulombR12.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open CoulombR3.Section4.Quadratic CoulombR3.Section4.Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : Density T} {Q : Density S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}
open CoulombR3.Section4.Units (Clock density density_law differential field_scaled first phase phase_norm scaled stretch stretch_pos timePhase timePhase_mem undo)
set_option synthInstance.maxSize 8192

lemma gradient_phase (P : Density T) (bp : 0 < b) (ht : b^3*t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (selfField (scaled b P.f) t) (b^6 • P.J (b^3*t) (b^2 • x)) x := by
  have g : HasFDerivAt (fun y : R3 => b^2 • y)
      (b^2 • ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).fun_const_smul (b^2)
  have a := ((P.de _ ht _).comp x g).fun_const_smul (b^4)
  rw [show selfField (scaled b P.f) t =
    fun y => b^4 • selfField P.f (b^3*t) (b^2 • y) from funext (field_scaled bp P.f t)]
  have e : (P.J (b^3*t) (b^2 • x)).comp (b^2 • ContinuousLinearMap.id ℝ R3) =
      b^2 • P.J (b^3*t) (b^2 • x) := by
    apply ContinuousLinearMap.ext
    intro y
    exact map_smul (P.J (b^3*t) (b^2 • x)) (b^2) y
  rw [e,smul_smul,show b^4*b^2 = b^6 by ring] at a
  exact a

lemma gradient_size (P : Density T) (bp : 0 < b)
    (ht : b^3*t ∈ Icc 0 T) (x : R3) :
    ‖fderiv ℝ (selfField (scaled b P.f) t) x‖ = b^6 * ‖P.J (b^3*t) (b^2 • x)‖ := by
  rw [(gradient_phase P bp ht x).fderiv,norm_smul,Real.norm_of_nonneg (by positivity)]

theorem gradient_sup (P : Density T) (bp : 0 < b) (ht : b^3*t ∈ Icc 0 T) :
    Tower.gradient (scaled b P.f) t = b^6 * P.D₀ (b^3*t) := by
  have e (x : R3) : ‖fderiv ℝ (selfField (scaled b P.f) t) x‖ ≤ b^6 * P.D₀ (b^3*t) := by
    rw [gradient_size P bp ht]
    exact mul_le_mul_of_nonneg_left (P.bd _ ht _) (by positivity)
  apply le_antisymm (ciSup_le e)
  have a : BddAbove (range fun x => ‖fderiv ℝ (selfField (scaled b P.f) t) x‖) :=
    ⟨_,by rintro _ ⟨x,rfl⟩; exact e x⟩
  rw [P.d_eq _ ht,mul_comm,← le_div_iff₀ (show 0 < b^6 by positivity)]
  refine ciSup_le fun x => (le_div_iff₀ (by positivity)).mpr ?_
  have v := le_ciSup a ((b^2)⁻¹ • x)
  rw [gradient_size P bp ht,smul_inv_smul₀ (pow_ne_zero 2 bp.ne'),mul_comm] at v
  exact v

theorem budget_invariant (P : Density T) (h : Clock b T S) :
    (∫ t in Icc 0 S, t*Tower.gradient (scaled b P.f) t) =
      ∫ t in Icc 0 T, t*P.D₀ t := by
  have r : EqOn (fun t => t*Tower.gradient (scaled b P.f) t)
      (fun t => b^3*((b^3*t)*P.D₀ (b^3*t))) (Icc 0 S) := by
    intro t ht
    dsimp only
    rw [gradient_sup P h.pos (h.mem ht)]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc r,integral_const_mul,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h.stop.le,← intervalIntegral.integral_of_le h.start.le]
  exact h.integral (fun t => t*P.D₀ t)

def fullD (P : Density T) (b t : ℝ) (z : PhasePoint) :=
  b^3 • (P.df (b^3*t) (phase b⁻¹ z)).comp (timePhase b)

lemma fullD_derivative (P : Density T) (h : Clock b T S)
    (ht : t ∈ Ioo 0 S) (z : PhasePoint) :
    HasFDerivAt (uncurry (scaled b P.f)) (fullD P b t z) (t,z) :=
  ((P.derivative _ (h.inner ht) (phase b⁻¹ z)).comp
    (t,z) (timePhase b).hasFDerivAt).fun_const_smul (b^3)

lemma fullD_vlasov (P : Density T) (h : Clock b T S)
    (ht : t ∈ Ioo 0 S) (z : PhasePoint) :
    fullD P b t z (1,z.2,selfField (scaled b P.f) t z.1) = 0 := by
  change b^3 • P.df (b^3*t) (phase b⁻¹ z)
    (timePhase b (1,z.2,selfField (scaled b P.f) t z.1)) = 0
  rw [differential h.pos,map_smul,P.vlasov _ (h.inner ht),smul_zero,smul_zero]

def dOne (P : Density T) (b t : ℝ) (z : PhasePoint) :=
  first b (P.phaseD (b^3*t) (phase b⁻¹ z))

lemma scaled_joint (P : Density T) (h : Clock b T S) :
    ContinuousOn (uncurry (scaled b P.f)) (Icc 0 S ×ˢ univ) :=
  continuousOn_const.mul (P.fc.comp (timePhase b).continuous.continuousOn (timePhase_mem h))

lemma joint_one (P : Density T) (h : Clock b T S) :
    ContinuousOn (uncurry (dOne P b)) (Icc 0 S ×ˢ univ) :=
  (first b).continuous.comp_continuousOn
    (P.phaseC.comp (timePhase b).continuous.continuousOn (timePhase_mem h))

lemma phase_one (P : Density T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    HasFDerivAt (scaled b P.f t) (dOne P b t z) z :=
  ((P.phaseDeriv _ (h.mem ht) (phase b⁻¹ z)).comp z (phase b⁻¹).hasFDerivAt).fun_const_smul (b^3)

def cap (P : Density T) (b : ℝ) :=
  (|b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖)) * P.cf

lemma cap_pos (P : Density T) (bp : 0 < b) : 0 < cap P b := by
  have := P.hcf
  unfold cap
  positivity

lemma bounds (P : Density T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    scaled b P.f t z ≤ cap P b ∧ ‖dOne P b t z‖ ≤ cap P b ∧ ∀ w, ‖dOne P b t z - dOne P b t w‖ ≤ cap P b * ‖z-w‖ := by
  have a := P.hcf
  have e : |b^3| ≤ |b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖) := by
    linarith [norm_nonneg (first b),mul_nonneg (norm_nonneg (first b)) (norm_nonneg (phase b⁻¹))]
  have q : ‖first b‖ ≤ |b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖) := by
    linarith [abs_nonneg (b^3),mul_nonneg (norm_nonneg (first b)) (norm_nonneg (phase b⁻¹))]
  have d : (‖first b‖ * ‖phase b⁻¹‖) ≤ |b^3| + ‖first b‖ + (‖first b‖ * ‖phase b⁻¹‖) := by
    linarith [abs_nonneg (b^3),norm_nonneg (first b)]
  refine ⟨?_,((first b).le_opNorm _).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (P.bounded _ (h.mem ht) _) h.factor.le).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans e) a.le)
  · exact (mul_le_mul_of_nonneg_left (P.derivBound _ (h.mem ht) _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right q a.le)
  · intro w
    unfold dOne
    rw [← map_sub]
    refine ((first b).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left (P.phaseLip _ (h.mem ht) _ _) (norm_nonneg _)).trans ?_
    rw [← map_sub]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((phase b⁻¹).le_opNorm (z-w)) a.le) (norm_nonneg _)).trans ?_
    rw [show ‖first b‖ * (P.cf * (‖phase b⁻¹‖ * ‖z-w‖)) =
       ‖first b‖ * ‖phase b⁻¹‖ * P.cf * ‖z-w‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d a.le) (norm_nonneg _)

lemma scaled_support (P : Density T) (h : Clock b T S)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) (ne : scaled b P.f t z ≠ 0) :
    ‖z.1‖ + ‖z.2‖ ≤ max 1 (2*stretch b*P.c₀) := by
  have j : P.f (b^3*t) (phase b⁻¹ z) ≠ 0 := fun e => ne (by rw [scaled,CoulombR3.Section4.Units.density,e,mul_zero])
  have a := P.jet.supp _ (h.mem ht) _ j
  have q := (phase_norm h.pos (phase b⁻¹ z)).trans
    (mul_le_mul_of_nonneg_left a (stretch_pos h.pos).le)
  rw [undo h.pos] at q
  exact le_max_of_le_right (by linarith [norm_fst_le z,norm_snd_le z])

lemma scaled_prob (P : Density T) (h : Clock b T S) :
    IsProbabilityMeasure (phaseDensity (scaled b P.f 0)) := by
  have m := density_law h.pos (P.jet.slice ⟨le_rfl,h.start.le⟩).measurable
  rw [scaled,mul_zero,← m.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff m.measurable.aemeasurable).mpr P.prob

def rescale (P : Density T) (h : Clock b T S) : Density S where
  f := scaled b P.f
  c₀ := max 1 (2*stretch b*P.c₀)
  cf := cap P b
  hc₀ := le_max_left ..
  hcf := cap_pos P h.pos
  fc := scaled_joint P h
  df := fullD P b
  derivative _ ht := fullD_derivative P h ht
  vlasov _ ht := fullD_vlasov P h ht
  phaseD := dOne P b
  phaseDeriv _ ht := phase_one P h ht
  derivBound _ ht z := (bounds P h ht z).2.1
  nonneg _ ht _ := mul_nonneg h.factor.le (P.nonneg _ (h.mem ht) _)
  bounded _ ht z := (bounds P h ht z).1
  support _ ht := scaled_support P h ht
  prob := scaled_prob P h
  phaseC := joint_one P h
  phaseLip _ ht z := (bounds P h ht z).2.2

lemma clock_budget (P : Density T) (h : Clock b T S) :
    (∫ t in Icc 0 S, t*(rescale P h).D₀ t) = ∫ t in Icc 0 T, t*P.D₀ t :=
  budget_invariant P h

end
end CoulombR12.Units
