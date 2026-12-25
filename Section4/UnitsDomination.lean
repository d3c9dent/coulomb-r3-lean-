import CoulombR3.Section4.UnitsPeak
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


lemma combined_up (v : F.Valid P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    combined (frame F h) (array b n x) t ≤ stretch b^2 * combined F x (b^3*t) := by
  unfold combined
  rw [errors_scale v h x ht,mul_add]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (observed_up v h x ht) _
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le (le_max_right ..) _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma peak_cap (v : F.Valid P) (h : Clock b T S) (x : State n)
    (e : BddAbove (combined F x '' Icc 0 T)) (ht : t ∈ Icc 0 S) :
    combined (frame F h) (array b n x) t ≤ stretch b^2 * F.peak x :=
  (combined_up v h x ht).trans
    (mul_le_mul_of_nonneg_left (le_csSup e ⟨_,h.mem ht,rfl⟩) (sq_nonneg _))

lemma regular_frame (v : F.Valid P) (h : Clock b T S) (p : Regular F n) :
    Regular (frame F h) n := by
  obtain ⟨E,m,a,w⟩ := p
  have j := pull_array v h n
  refine ⟨array b⁻¹ n ⁻¹' E,j.measurable m,j.quasiMeasurePreserving.ae a,?_⟩
  intro y hy
  let x := array b⁻¹ n y
  obtain ⟨s,e⟩ := w x hy
  rw [← show array b n x = y from array_undo h.pos y]
  refine ⟨array_safe h.pos s,stretch b^2 * F.peak x,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact peak_cap v h x e ht

lemma peak_norm (v : F.Valid P) (h : Clock b T S) (p : Regular F n) :
    ∀ᵐ x ∂F.ensemble n, ‖(frame F h).peak (array b n x)‖ ≤ stretch b^2*‖F.peak x‖ := by
  obtain ⟨E,_,a,w⟩ := p
  filter_upwards [a] with x hx
  have e := (w x hx).2
  have bnd : BddAbove (combined (frame F h) (array b n x) '' Icc 0 S) :=
    ⟨stretch b^2 * F.peak x,by rintro _ ⟨t,ht,rfl⟩; exact peak_cap v h x e ht⟩
  have nn : 0 ≤ (frame F h).peak (array b n x) :=
    (combined_nn _ _ 0).trans (le_csSup bnd ⟨0,⟨le_rfl,h.stop.le⟩,rfl⟩)
  rw [Real.norm_of_nonneg nn]
  exact (Energy.sup_le h.stop.le (fun t ht => peak_cap v h x e ht)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))

end
end CoulombR3.Section4.Units
