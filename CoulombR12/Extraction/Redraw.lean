import CoulombR12.Extraction.Stage

/-! Resampling a prescribed set of coordinates under a different law of the same total mass. The conditional distribution on a block can be atomic. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Extraction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section3.Pins
open ProbabilityTheory
variable {ι : Type} [Fintype ι]

lemma swap_law (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (D : Finset ι) (same : ∀ i ∉ D, μ i = ν i) (mass : ∀ i ∈ D, μ i univ = ν i univ) :
    MeasurePreserving (mix D) ((Measure.pi μ).prod (Measure.pi (draw ν))) (Measure.pi ν) := by
  have meas : Measurable (mix D) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D <;> simp [mix,hi] <;> fun_prop
  refine ⟨meas,(Measure.pi_eq ?_).symm⟩
  intro S hS
  let A := fun i => if i ∈ D then univ else S i
  let B := fun i => if i ∈ D then S i else univ
  have eq : mix D ⁻¹' univ.pi S = univ.pi A ×ˢ univ.pi B := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod,A,B,mix]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases a₀ : i ∈ D <;> simp_all
    rintro ⟨a,b⟩ i
    specialize a i
    specialize b i
    by_cases a₀ : i ∈ D <;> simp_all
  rw [Measure.map_apply meas (MeasurableSet.pi countable_univ (fun i _ => hS i)),
    eq,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ D
  · simpa [A,B,hi,draw,mass i hi] using times_cond (ν i) MeasurableSet.univ (S i)
  simp [A,B,hi,same i hi]

theorem redraw (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (D : Finset ι)
    (same : ∀ i ∉ D, μ i = ν i) (eq : ∀ i ∈ D, μ i univ = ν i univ)
    (Q : ι → Set ℝ)
    (mass : ∀ i ∈ D, (ν i).real univ ≤ 40 * (ν i).real (Q i))
    (pos : ∀ i ∈ D, 0 < (ν i).real univ)
    {S T : Set (ι → ℝ)} (m : MeasurableSet T)
    (ok : ∀ x ∈ S, ∀ y, (∀ i ∈ D, y i ∈ Q i) → mix D (x,y) ∈ T) :
    (Measure.pi μ).real S ≤ 40^D.card * (Measure.pi ν).real T := by
  let box := univ.pi (fun i => if i ∈ D then Q i else univ)
  have sub : S ×ˢ box ⊆ mix D ⁻¹' T := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply ok x hx y
    intro i hi
    simpa [hi] using hy i (mem_univ _)
  have h := measureReal_mono (μ:=(Measure.pi μ).prod (Measure.pi (draw ν))) sub
  rw [measureReal_prod_prod,measureReal_def (μ:= (Measure.pi μ).prod _),
    ← Measure.map_apply (swap_law μ ν D same eq).measurable m,(swap_law μ ν D same eq).map_eq] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 40^D.card))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right measureReal_nonneg (draw_box ν D Q mass pos)

end
end CoulombR12.Extraction
