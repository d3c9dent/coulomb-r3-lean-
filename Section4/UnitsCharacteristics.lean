import CoulombR3.Section4.UnitsEvolution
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


open Picard.Box

lemma time_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (i : IntervalIntegrable f volume 0 (b^3*t)) (L : E →L[ℝ] E) :
    L (∫ r in (0:ℝ)..b^3*t, f r) = ∫ r in (0:ℝ)..t, b^3 • L (f (b^3*r)) := by
  rw [← L.intervalIntegral_comp_comm i,intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun r => L (f r)),mul_zero]

lemma vector_scaled (bp : 0 < b) (f : ℝ → PhasePoint → ℝ) (t : ℝ) (z : PhasePoint) :
    b^3 • phase b (vector f (b^3*t) z) = vector (scaled b f) t (phase b z) := by
  simp only [phase_apply,vector,Prod.smul_mk,field_phase bp,smul_smul]
  rw [show b^3*(b^2)⁻¹ = b by field_simp,show b^3*b = b^4 by ring]

lemma along_int (_v : F.Valid P) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    IntervalIntegrable (fun r => vector P.f r (F.Φ r z)) volume 0 t := by
  have a : Continuous (fun r => F.Φ r z) :=
    F.joint.comp (continuous_id.prodMk continuous_const)
  have u := (InitialWindow.mild P).toBox.vi _ a.continuousOn
  exact (u.mono_set (uIcc_subset_Icc
    (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩) ht)).intervalIntegrable

lemma frame_ode (v : F.Valid P) (h : Clock b T S) (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    (frame F h).Φ t z = z +
      ∫ r in (0:ℝ)..t, vector (scaled b P.f) r ((frame F h).Φ r z) := by
  let w := phase b⁻¹ z
  change phase b (F.Φ (b^3*t) w) = _
  have q : F.Φ (b^3*t) w = w +
      ∫ r in (0:ℝ)..b^3*t, vector P.f r (F.Φ r w) := v.ode _ (h.mem ht) w
  rw [q,map_add,time_change (along_int v (h.mem ht) w),show phase b w = z from undo h.pos z]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => vector_scaled h.pos P.f r (F.Φ (b^3*r) w)

lemma frame_valid (v : F.Valid P) (h : Clock b T S) (eq : Q.f = scaled b P.f) :
    (frame F h).Valid Q := by
  refine ⟨?_,?_,?_,fun t ht => conjugate h.pos (v.volume _ (h.mem ht)),
    fun t ht => frame_transport v h ht⟩
  · intro t ht
    rw [eq]
    change density b (F.f (b^3*t)) = _
    rw [v.fit _ (h.mem ht)]
    rfl
  · intro z
    change phase b (F.Φ (b^3*0) (phase b⁻¹ z)) = z
    rw [mul_zero,v.start,undo h.pos]
  · intro t ht z
    rw [eq]
    exact frame_ode v h ht z

end
end CoulombR3.Section4.Units
