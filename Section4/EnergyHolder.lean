import CoulombR3.Section4.EnergyPeak
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma lp_real {f : X → ℝ} (m : AEMeasurable f μ) (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) μ ↔ Integrable (fun x => ‖f x‖ ^ p) μ := by
  rw [←integrable_norm_rpow_iff m.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]

lemma exponent_pair (hp : 0 < p) (hpq : p < b) :
    (b/p).HolderConjugate (b/(b-p)) := by
  rw [Real.holderConjugate_iff]
  have h := hp.trans hpq
  refine ⟨(one_lt_div hp).mpr hpq,?_⟩
  rw [inv_div,inv_div,←add_div,add_sub_cancel,div_self h.ne']

/-- Hölder on any failure set, including sets of probability zero. -/
lemma restricted_power [IsFiniteMeasure μ] {f : X → ℝ} (hf : AEMeasurable f μ)
    (hp : 0 < p) (hpq : p < b) (i : Integrable (fun x => ‖f x‖^b) μ)
    (bd : (∫ x, ‖f x‖ ^ b ∂μ) ≤ C) (s : Set X) :
    (∫ x in s, ‖f x‖ ^ p ∂μ) ≤ C^(p/b) * μ.real s ^ (1-p/b) := by
  have bp := hp.trans hpq
  have hc := exponent_pair hp hpq
  let g (x : X) := ‖f x‖^p
  have a (x) : 0 ≤ g x := Real.rpow_nonneg (norm_nonneg _) _
  have e (x) : g x ^ (b/p) = ‖f x‖ ^ b := by
    unfold g
    rw [←Real.rpow_mul (norm_nonneg _),mul_div_cancel₀ b hp.ne']
  have l : MemLp g (ENNReal.ofReal (b/p)) (μ.restrict s) := by
    apply (lp_real (hf.restrict.norm.pow_const p) hc.pos).mpr
    change Integrable (fun x => ‖g x‖ ^ (b/p)) (μ.restrict s)
    simp only [Real.norm_of_nonneg (a _),e]
    exact i.restrict
  have v := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall a) (Eventually.of_forall (fun _ => zero_le_one)) l
    (memLp_const (1:ℝ))
  have z : 1/(b/(b-p)) = 1-p/b := by
    rw [one_div,inv_div,sub_div,div_self bp.ne']
  simp only [mul_one,e,Real.one_rpow,integral_const,smul_eq_mul,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter,z,one_div_div] at v
  refine v.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ ?_
    (div_nonneg hp.le bp.le)) (Real.rpow_nonneg measureReal_nonneg _))
  · exact integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  exact (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _) i).trans bd

end
end CoulombR3.Section4.Energy
