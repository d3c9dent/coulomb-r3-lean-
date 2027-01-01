import CoulombR12.PairTest.Score

/-! The two-particle test in the discussion of BBGKY. Mixtures, symmetry and the probability normalization of total variation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarginalExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
open PairTest (Pair gap ray shift test diff)
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}
    {f : Pair → ℝ}

def mix (s : ℝ) (P Q : Measure Pair) :=
  ENNReal.ofReal (1-s) • P + ENNReal.ofReal s • Q

def reflect (Q : Measure Pair) := Q.map Prod.swap
def symmetric (Q : Measure Pair) := reflect Q = Q

lemma prob [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : s ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (mix s P Q) := by
  constructor
  rw [mix,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr h.2) h.1,sub_add_cancel,ENNReal.ofReal_one]

lemma real (h : s ∈ Icc (0:ℝ) 1) [IsFiniteMeasure P] [IsFiniteMeasure Q] (E : Set Pair) :
    (mix s P Q).real E = (1-s)*P.real E+s*Q.real E := by
  have m (μ : Measure Pair) [IsFiniteMeasure μ] (s : ℝ) : ENNReal.ofReal s * μ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [mix,measureReal_def,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_add (m P _) (m Q _),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.2),ENNReal.toReal_ofReal h.1]
  rfl

lemma variation [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : s ∈ Icc (0:ℝ) 1) :
    tv (mix s P Q) P ≤ s := by
  apply tv_le
  intro E _
  rw [real h,show (1-s)*P.real E+s*Q.real E-P.real E = s*(Q.real E-P.real E) by ring,
    abs_mul,abs_of_nonneg h.1]
  apply mul_le_of_le_one_right h.1
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

lemma integrate (h : s ∈ Icc (0:ℝ) 1) (p : Integrable f P) (q : Integrable f Q) :
    (∫ z, f z ∂mix s P Q) = (1-s)*(∫ z, f z ∂P)+s*(∫ z, f z ∂Q) := by
  rw [mix,integral_add_measure (p.smul_measure ENNReal.ofReal_ne_top)
    (q.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.2),ENNReal.toReal_ofReal h.1,smul_eq_mul,smul_eq_mul]

lemma reflected (s : ℝ) (P Q : Measure Pair) :
    reflect (mix s P Q) = mix s (reflect P) (reflect Q) := by
  rw [reflect,mix,Measure.map_add _ _ measurable_swap,Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_smul _ measurable_swap.aemeasurable]
  rfl

lemma twice (Q : Measure Pair) : reflect (reflect Q) = Q := by
  simp [reflect,Measure.map_map measurable_swap measurable_swap,Function.comp_def]

lemma symm (p : symmetric P) (q : symmetric Q) (s : ℝ) : symmetric (mix s P Q) := by
  unfold symmetric at *
  rw [reflected,p,q]

end
end CoulombR12.MarginalExample
