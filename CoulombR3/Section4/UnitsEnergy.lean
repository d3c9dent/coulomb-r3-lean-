import CoulombR3.Section4.UnitsWasserstein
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


lemma ke_scale (bp : 0 < b) (z : PhasePoint) :
    Energy.ke (phase b z) = b^2 * Energy.ke z := by
  simp only [Energy.ke,phase_apply,norm_smul,Real.norm_of_nonneg bp.le]
  ring

lemma pe_scale (b : ℝ) (z w : PhasePoint) :
    Energy.pe (phase b z) (phase b w) = b^2 * Energy.pe z w := by
  simp only [Energy.pe,phase_apply,← smul_sub,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ (b^2)⁻¹ by positivity),mul_inv,inv_inv]

lemma kin_scale (bp : 0 < b) (x : State n) :
    Energy.kin (array b n x) = b^2 * Energy.kin x := by
  rw [Energy.kinetic_formula,Energy.kinetic_formula]
  simp only [entry,phase_apply,norm_smul,Real.norm_of_nonneg bp.le,
    mul_pow,← Finset.mul_sum,mul_div_assoc]

lemma pot_scale (b : ℝ) (x : State n) :
    Energy.pot (array b n x) = b^2 * Energy.pot x := by
  rw [Energy.potential_formula,Energy.potential_formula]
  simp only [dist_scale,mul_inv,inv_inv,← Finset.mul_sum,mul_div_assoc]

lemma kinetic_scale (v : F.Valid P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    (frame F h).kinetic t = b^2 * F.kinetic (b^3*t) := by
  unfold kinetic
  rw [← (frame_law v h ht).integral_comp (phase_embed h.pos) Energy.ke]
  simp_rw [ke_scale h.pos,integral_const_mul]

lemma potential_scale (v : F.Valid P) (h : Clock b T S) (ht : t ∈ Icc 0 S) :
    (frame F h).potential t = b^2 * F.potential (b^3*t) := by
  have := law_prob v (h.mem ht)
  have m := frame_law v h ht
  have i := (m.prod m).integral_comp ((phase_embed h.pos).prodMap (phase_embed h.pos))
    (fun z => Energy.pe z.1 z.2)
  simp only [Prod.map_fst,Prod.map_snd,pe_scale,integral_const_mul] at i
  rw [potential,potential,← i]
  ring

lemma errors_scale (v : F.Valid P) (h : Clock b T S) (x : State n) (ht : t ∈ Icc 0 S) :
    (frame F h).errors (array b n x) t = b^2 * F.errors x (b^3*t) := by
  unfold errors
  rw [runs h.pos x ht.1,kin_scale h.pos,pot_scale,kinetic_scale v h ht,potential_scale v h ht]
  simp only [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg b),mul_add]

end
end CoulombR3.Section4.Units
