import CoulombR3.Section4.UnitsCharacteristics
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


def array (b : ℝ) (n : ℕ) : State n →L[ℝ] State n :=
  ContinuousLinearMap.pi fun i => (phase b).comp (ContinuousLinearMap.proj i)

@[simp] lemma entry (b : ℝ) (x : State n) (i : Fin n) : array b n x i = phase b (x i) := rfl

lemma array_cancel (bp : 0 < b) (x : State n) : array b⁻¹ n (array b n x) = x :=
  funext fun i => cancel bp (x i)
lemma array_undo (bp : 0 < b) (x : State n) : array b n (array b⁻¹ n x) = x :=
  funext fun i => undo bp (x i)

lemma array_embed (bp : 0 < b) (n : ℕ) : MeasurableEmbedding (array b n) := by
  let e : State n ≃ₜ State n :=
    { toFun := array b n
      invFun := array b⁻¹ n
      left_inv := array_cancel bp
      right_inv := array_undo bp
      continuous_toFun := (array _ _).continuous
      continuous_invFun := (array _ _).continuous }
  exact e.measurableEmbedding

lemma iid (n : ℕ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (m : MeasurePreserving (phase b) ρ σ) :
    MeasurePreserving (array b n) (copies ρ n) (copies σ n) :=
  measurePreserving_pi (fun _ : Fin n => ρ) (fun _ => σ)
    (f:=fun _ => phase b) (fun _ => m)

lemma array_law (v : F.Valid P) (h : Clock b T S) (n : ℕ) :
    MeasurePreserving (array b n) (F.ensemble n) ((frame F h).ensemble n) := by
  have a := initial_law v h
  have i := law_prob v (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,h.start.le⟩)
  have j : IsProbabilityMeasure ((frame F h).law 0) := by
    rw [← a.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff a.measurable.aemeasurable).mpr i
  exact iid n a

lemma array_diff (b : ℝ) (x : State n) (i j : Fin n) :
    diff (array b n x) i j = (b^2)⁻¹ • diff x i j :=
  (smul_sub (b^2)⁻¹ (x i).1 (x j).1).symm

lemma dist_scale (b : ℝ) (x : State n) (i j : Fin n) :
    ‖diff (array b n x) i j‖ = (b^2)⁻¹*‖diff x i j‖ := by
  rw [array_diff,norm_smul,Real.norm_of_nonneg (by positivity)]

lemma array_safe (bp : 0 < b) (hx : x ∈ safe 0) : array b n x ∈ safe 0 := by
  intro i j ne
  rw [dist_scale]
  exact mul_pos (by positivity) (hx i j ne)

lemma safe_iff (bp : 0 < b) : array b n x ∈ safe 0 ↔ x ∈ safe 0 :=
  ⟨fun e => by simpa only [array_cancel bp] using array_safe (inv_pos.mpr bp) e,array_safe bp⟩

end
end CoulombR3.Section4.Units
