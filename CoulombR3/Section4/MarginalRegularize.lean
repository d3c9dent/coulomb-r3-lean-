import CoulombR3.Section4.MarginalRoot
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


def cell (R : ℝ) := Metric.closedBall (0:PhasePoint) R
def size (R : ℝ) := volume.real (cell R)
def pad (R η : ℝ) := (cell R).indicator (fun _ => η)
def normalizer (R η : ℝ) := 1+η*size R

def regular (B : ExtendedBackground) (t R η : ℝ) (z : PhasePoint) :=
  (B.f t z + pad R η z) / normalizer R η

def referenceLaw (B : ExtendedBackground) (t R η : ℝ) := phaseDensity (regular B t R η)

lemma compact_cell (R : ℝ) : IsCompact (cell R) := isCompact_closedBall _ _
lemma cell_m (R : ℝ) : MeasurableSet (cell R) := (compact_cell R).measurableSet
lemma size_nn (R : ℝ) : 0 ≤ size R := measureReal_nonneg
lemma normalizer_one (R : ℝ) (ep : 0 ≤ η) : 1 ≤ normalizer R η :=
  le_add_of_nonneg_right (mul_nonneg ep (size_nn R))
lemma normalizer_pos (R : ℝ) (ep : 0 ≤ η) : 0 < normalizer R η :=
  zero_lt_one.trans_le (normalizer_one _ ep)
lemma pad_nn (R : ℝ) (ep : 0 ≤ η) (z : PhasePoint) : 0 ≤ pad R η z :=
  indicator_nonneg (fun _ _ => ep) _
lemma pad_in (h : ‖z‖ ≤ R) (η : ℝ) : pad R η z = η :=
  indicator_of_mem (show z ∈ cell R by simpa [cell,Metric.mem_closedBall] using h) _
lemma pad_int (R η : ℝ) : Integrable (pad R η) := by
  rw [pad,integrable_indicator_iff (cell_m _)]
  exact integrableOn_const (compact_cell _).measure_lt_top.ne
lemma pad_integral (R η : ℝ) : (∫ z, pad R η z) = η*size R := by
  rw [pad,integral_indicator_const _ (cell_m _),smul_eq_mul,mul_comm]; rfl

lemma density_total (ht : t ∈ Icc 0 B.T) :
    Integrable (B.f t) ∧ (∫ z, B.f t z) = 1 := by
  have a := (B.hf_prob t ht).measure_univ
  rw [phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at a
  have m := (B.hf_meas t).ennreal_ofReal.aemeasurable (μ:=volume)
  have i := integrable_toReal_of_lintegral_ne_top m (a ▸ ENNReal.one_ne_top)
  have b := integral_toReal m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  rw [a,ENNReal.toReal_one] at b
  simp only [ENNReal.toReal_ofReal (B.hf_nonneg _ ht _)] at i b
  exact ⟨i,b⟩

lemma regular_m (B : ExtendedBackground) (t R η : ℝ) : Measurable (regular B t R η) :=
  ((B.hf_meas t).add (measurable_const.indicator (cell_m R))).div_const _

lemma regular_nn (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) (z : PhasePoint) :
    0 ≤ regular B t R η z :=
  div_nonneg (add_nonneg (B.hf_nonneg t ht z) (pad_nn R ep z)) (normalizer_pos _ ep).le

lemma reference_prob (ht : t ∈ Icc 0 B.T) (R : ℝ) (ep : 0 ≤ η) :
    IsProbabilityMeasure (referenceLaw B t R η) := by
  obtain ⟨i,b⟩ := density_total ht
  have a : Integrable (regular B t R η) := (i.add (pad_int R η)).div_const _
  constructor
  rw [referenceLaw,phaseDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal a (Eventually.of_forall (regular_nn ht R ep)),
    ENNReal.ofReal_eq_one]
  unfold regular
  rw [integral_div,integral_add i (pad_int R η),b,pad_integral]
  exact div_self (normalizer_pos R ep).ne'

end
end CoulombR3.Section4.Marginal
