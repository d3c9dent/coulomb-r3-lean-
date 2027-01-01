import CoulombR12.Plain.Integral
import CoulombR12.Chords.Branches

/-! Finite product laws with atoms, and measurable sections depending on the initial state. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open MeasurableSpace
open CoulombR3.Section3.TreeVolume (density_pi)
variable {X I Y : Type} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]

/-- Absolute continuity for the entire family of clocks, allowing atomic clocks. -/
lemma dominated {μ ν : I → Measure X} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, ν i ≪ μ i) : Measure.pi ν ≪ Measure.pi μ := by
  let f (i : I) (x : X) := ENNReal.ofReal (((ν i).rnDeriv (μ i)) x).toReal
  have m (i) : Measurable (f i) := (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal
  have e : ν = fun i => (μ i).withDensity (f i) := by
    funext i
    refine (Measure.withDensity_rnDeriv_eq _ _ (h i)).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top (ν i) (μ i)] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  rw [e,density_pi _ f m (fun _ _ => ENNReal.ofReal_ne_top)]
  exact withDensity_absolutelyContinuous _ _

def Family (μ : X → Measure Y) : Prop :=
  ∀ s : Set Y, MeasurableSet s → Measurable fun x => μ x s

lemma product {μ : X → I → Measure Y} [∀ x i, IsFiniteMeasure (μ x i)]
    (h : ∀ i, Family fun x => μ x i) : Family fun x => Measure.pi (μ x) := by
  have u : Measurable fun x => Measure.pi (μ x) univ := by
    simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ => h i _ MeasurableSet.univ
  intro s hs
  induction s, hs using induction_on_inter (generateFrom_pi (α:=fun _ : I => Y)).symm (isPiSystem_pi (α:=fun _ : I => Y)) with
  | empty => simp
  | basic s hs =>
    obtain ⟨t,ht,rfl⟩ := hs
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => h i _ (ht i (mem_univ _))
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _)]
    exact u.sub ih
  | iUnion f dis m ih =>
    simp_rw [measure_iUnion dis m]
    exact Measurable.tsum ih

lemma section_measure {μ : X → Measure Y} [∀ x, IsFiniteMeasure (μ x)]
    (h : Family μ) {R : Set (X × Y)} (m : MeasurableSet R) :
    Measurable fun x => μ x (Prod.mk x ⁻¹' R) := by
  induction R, m using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    convert (h t ht).indicator hs using 1
    funext x
    by_cases b : x ∈ s <;> simp [b]
  | compl s hs ih =>
    simp_rw [preimage_compl,measure_compl (measurable_prodMk_left hs) (measure_ne_top _ _)]
    exact (h _ MeasurableSet.univ).sub ih
  | iUnion f dis m ih =>
    have e (x : X) : μ x (Prod.mk x ⁻¹' ⋃ i, f i) = ∑' i, μ x (Prod.mk x ⁻¹' f i) := by
      rw [preimage_iUnion,measure_iUnion]
      exacts [dis.mono fun _ _ => .preimage _,fun i => measurable_prodMk_left (m i)]
    simpa only [e] using Measurable.tsum ih

end
end CoulombR12.Draws
