import CoulombR3.Section4.EnergySpatial
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma moved {u : X → Y} {f : Y → ℝ} (e : MeasurePreserving u μ ν)
    (m : Measurable f) : (∫ x, f (u x) ∂μ) = ∫ y, f y ∂ν := by
  rw [←e.map_eq,integral_map e.measurable.aemeasurable m.aestronglyMeasurable]

def pairMoment (p : ℝ) (z : PhasePoint × PhasePoint) := pe z.1 z.2 ^ p

lemma pe_meas : Measurable (uncurry pe) := by unfold uncurry pe;fun_prop

lemma pair_meas (p : ℝ) : Measurable (pairMoment p) := by
  unfold pairMoment pe; fun_prop

lemma pe_nn (z w : PhasePoint) : 0 ≤ pe z w := by unfold pe;positivity
lemma pair_nn (p : ℝ) (x : PhasePoint × PhasePoint) : 0 ≤ pairMoment p x :=
  Real.rpow_nonneg (pe_nn ..) _

lemma per_site (ht : t ∈ Icc 0 B.T) (hp : 0 < p) (h : p < 3) (z : PhasePoint) :
    Integrable (fun w => pairMoment p (z,w)) (law B t) ∧
    (∫ w, pairMoment p (z,w) ∂law B t) ≤ momentCap B p := by
  have := prob ht
  let f (w : PhasePoint) := z.1-w.1
  have e : MeasurePreserving f (law B t) ((space B t).map (fun w => z.1-w)) :=
    ⟨measurable_const.sub measurable_fst,
      (Measure.map_map (measurable_const.sub measurable_id) measurable_fst).symm⟩
  have g := (local_int h).smul_measure (c:=ENNReal.ofReal (densityCap B)) ENNReal.ofReal_ne_top
  have i := (e.integrable_comp (local_meas p).aestronglyMeasurable).mpr
    (g.mono_measure (sub_le ht z.1))
  have a (w : PhasePoint) : pairMoment p (z,w) ≤ 1 + localPower p (f w) := by
    unfold pairMoment pe
    rw [Real.inv_rpow (norm_nonneg _),←Real.rpow_neg (norm_nonneg _)]
    exact power_split hp _
  have d : Integrable (fun w => pairMoment p (z,w)) (law B t) :=
    ((integrable_const (1:ℝ)).add i).mono'
      ((pair_meas _).comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun w => (Real.norm_of_nonneg (pair_nn ..)).le.trans (a w))
  refine ⟨d,(integral_mono d ((integrable_const (1:ℝ)).add i) a).trans ?_⟩
  rw [integral_add' (integrable_const _) i,integral_const,probReal_univ,one_smul]
  apply add_le_add_right
  apply le_trans (moved e (local_meas p)).le
  apply (integral_mono_measure (sub_le ht z.1) (Eventually.of_forall (local_nn _)) g).trans_eq
  rw [integral_smul_measure,ENNReal.toReal_ofReal (cap_nn B),smul_eq_mul]

theorem moment (ht : t ∈ Icc 0 B.T) (hp : 0 < p) (h : p < 3) :
    Integrable (pairMoment p) (twin B t) ∧
    (∫ q, pairMoment p q ∂twin B t) ≤ momentCap B p := by
  have := prob ht
  let f z := ∫ w, pairMoment p (z,w) ∂law B t
  have g := per_site ht hp h
  have nf (z) : 0 ≤ f z := integral_nonneg fun _ => pair_nn ..
  have i : Integrable f (law B t) := Integrable.of_bound
    (pair_meas p).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (momentCap B p) (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (nf z)).le.trans (g z).2)
  have j : Integrable (pairMoment p) (twin B t) := by
    refine (integrable_prod_iff (pair_meas _).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z => (g z).1,?_⟩
    simp only [Real.norm_of_nonneg (pair_nn ..)]
    exact i
  refine ⟨j,?_⟩
  unfold twin
  rw [integral_prod _ j]
  simpa using integral_mono i (integrable_const (momentCap B p)) (fun z => (g z).2)

end
end CoulombR3.Section4.Energy
