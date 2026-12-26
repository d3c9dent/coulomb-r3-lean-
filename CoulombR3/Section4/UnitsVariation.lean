import CoulombR3.Section4.UnitsImpulse
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


lemma dilation_variation (h : Clock b T S) {f g : ℝ → R3}
    (e : ∀ t ∈ Icc 0 S, g t = b • f (b^3*t))
    (a : BoundedVariationOn f (Icc 0 T)) :
    BoundedVariationOn g (Icc 0 S) ∧ bulkTotalVariation g S ≤ b * bulkTotalVariation f T := by
  let k : ℝ≥0 := ⟨b,h.pos.le⟩
  let σ := fun x : R3 => b • x
  let τ := fun t : ℝ => b^3*t
  have l : LipschitzWith k σ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [σ,k,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg h.pos.le]
    exact le_rfl
  have m : MonotoneOn τ (Icc 0 S) := fun _ _ _ _ p => mul_le_mul_of_nonneg_left p h.factor.le
  have u : eVariationOn g (Icc 0 S) ≤ (k : ℝ≥0∞) * eVariationOn f (Icc 0 T) := by
    rw [eVariationOn.congr (show EqOn g (σ ∘ f ∘ τ) (Icc 0 S) from fun t ht => e t ht)]
    refine (l.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)).trans ?_
    exact mul_le_mul_right (eVariationOn.comp_le_of_monotoneOn f τ m h.onto.1) _
  have p := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r:=k)) a
  refine ⟨ne_top_of_le_ne_top p u,?_⟩
  have v := ENNReal.toReal_mono p u
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at v
  exact v

def impulse (x : State n) (i j : Fin n) (T : ℝ) :=
  (n:ℝ)⁻¹ * ∫ t in Icc 0 T, (‖diff (run x t) i j‖ ^ 2)⁻¹

lemma pair_scale (h : Clock b T S) (x : State n) (i j : Fin n) :
    impulse (array b n x) i j S = b * impulse x i j T := by
  let f (t : ℝ) := (‖diff (run x t) i j‖^2)⁻¹
  have a := h.integral f
  unfold impulse
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h.stop.le,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h.start.le,← a,
    mul_left_comm b,← smul_eq_mul b,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le h.stop.le
  intro t ht
  dsimp only
  rw [runs h.pos _ ht.1.le,dist_scale,mul_pow,mul_inv,inv_pow,inv_inv,smul_smul,smul_eq_mul]
  unfold f
  ring

variable {H : GroupSystem n}
lemma impulse_original (o : IsOrbit B x B.T H) (i j : Fin n) :
    impulse x i j B.T = H.I_int i j (Icc 0 B.T) := by
  rw [impulse,GroupSystem.I_int,o.2.2.2.2.1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [Rates.realized o ht]
  rfl

lemma variation_original (o : IsOrbit B x B.T H) (h : Clock b B.T S)
    (i : Fin n) (p : BoundedVariationOn (H.v i) (Icc 0 B.T)) :
    let v := fun t => (run (array b n x) t i).2
    BoundedVariationOn v (Icc 0 S) ∧ bulkTotalVariation v S ≤ b * bulkTotalVariation (H.v i) B.T := by
  apply dilation_variation h _ p
  intro t ht
  rw [runs h.pos _ ht.1, Rates.realized o (h.mem ht)]
  rfl

end
end CoulombR3.Section4.Units
