import CoulombR3.Section4.RatesTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


/-- A transport plan with prescribed marginals. The cost below is minimized over
all such plans with finite integral, without any optimal-plan assumption. -/
structure Plan (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) : Prop where
  left : π.map Prod.fst = μ
  right : π.map Prod.snd = ν

def costs (f : X → Y → ℝ) (μ : Measure X) (ν : Measure Y) :=
  {a : ℝ | ∃ π, Plan μ ν π ∧ Integrable (uncurry f) π ∧ a = ∫ p, f p.1 p.2 ∂π}

def infCost (f : X → Y → ℝ) (μ : Measure X) (ν : Measure Y) :=
  sInf (costs f μ ν)

lemma infCost_nn (hf : ∀ i j, 0 ≤ f i j) (μ : Measure X) (ν : Measure Y) :
    0 ≤ infCost f μ ν := by
  by_cases e : (costs f μ ν).Nonempty
  · refine le_csInf e ?_
    rintro _ ⟨π,_,_,rfl⟩
    exact integral_nonneg (fun _ => hf ..)
  simp [infCost,not_nonempty_iff_eq_empty.mp e]

lemma selfPlan (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : Plan μ ν (μ.prod ν) :=
  ⟨by rw [Measure.map_fst_prod,measure_univ,one_smul],
    by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩

namespace Plan
variable (h : Plan μ ν π)
include h

lemma prob [IsProbabilityMeasure μ] : IsProbabilityMeasure π := by
  constructor
  simpa using (Measure.map_apply (μ:=π) measurable_fst MeasurableSet.univ).symm.trans
    (by rw [h.left,measure_univ])

lemma apply (hf : ∀ i j, 0 ≤ f i j) (hi : Integrable (uncurry f) π) :
    infCost f μ ν ≤ ∫ p, f p.1 p.2 ∂π := by
  refine csInf_le ⟨0,?_⟩ ⟨π,h,hi,rfl⟩
  rintro _ ⟨q,_,_,rfl⟩
  exact integral_nonneg (fun _ => hf ..)

lemma lift_left {p : X → Prop} (hp : ∀ᵐ i ∂μ, p i) : ∀ᵐ z ∂π, p z.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by rwa [h.left])

lemma lift_right {p : Y → Prop} (hp : ∀ᵐ i ∂ν, p i) : ∀ᵐ z ∂π, p z.2 :=
  ae_of_ae_map measurable_snd.aemeasurable (by rwa [h.right])

lemma move {g : X → Z} {k : Y → W} (mg : Measurable g) (mk : Measurable k) :
    Plan (μ.map g) (ν.map k) (π.map (Prod.map g k)) := by
  constructor
  · rw [Measure.map_map measurable_fst (mg.prodMap mk),← h.left,Measure.map_map mg measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd (mg.prodMap mk),← h.right,Measure.map_map mk measurable_snd]
    rfl

lemma intLeft {g : X → ℝ} (mg : Measurable g) :
    (∫ p, g p.1 ∂π) = ∫ x, g x ∂μ := by
  rw [←h.left, integral_map measurable_fst.aemeasurable mg.aestronglyMeasurable]

lemma intRight {g : Y → ℝ} (mg : Measurable g) :
    (∫ p, g p.2 ∂π) = ∫ y, g y ∂ν := by
  rw [←h.right, integral_map measurable_snd.aemeasurable mg.aestronglyMeasurable]

end Plan

def uniform (n : ℕ) : Measure (Fin n) := (n:ℝ≥0∞)⁻¹ • Measure.count

instance [NeZero n] : IsProbabilityMeasure (uniform n) := by
  constructor
  rw [uniform,smul_apply,smul_eq_mul,Measure.count_univ]
  simp [ENat.card_eq_coe_fintype_card,ENNReal.inv_mul_cancel,NeZero.ne n]

lemma uniform_integral (g : Fin n → ℝ) :
    (∫ i, g i ∂uniform n) = (∑ i, g i) / n := by
  rw [uniform,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_inv_mul]

end
end CoulombR3.Section4.Quadratic
