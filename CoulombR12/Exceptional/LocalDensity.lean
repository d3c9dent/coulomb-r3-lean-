import CoulombR12.Exceptional.Thin
import CoulombR12.Returns.Duration

/-! (local:density) with a bounded velocity domain. The space coordinate is
restricted only in the space-time integral. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}


abbrev Slice := ℝ × Pair
def sliceLaw (T R : ℝ) := (times T).prod (pairs R)
instance finiteSlice : IsFiniteMeasure (sliceLaw T R) := by unfold sliceLaw; infer_instance

def testing (P : Density T) (K : Set PhasePoint) (d r : ℝ) :=
  (MeasurableEquiv.prodAssoc : Test ≃ᵐ Launch × Slice).symm ⁻¹'
    (restricted P K r ∩ (lag d ×ˢ (univ : Set Pair)))

def localDensity (P : Density T) (K : Set PhasePoint) (R d r : ℝ) :=
  fibre (sliceLaw T R) (testing P K d r)

theorem testing_meas (P : Density T) (m : MeasurableSet K) (d r : ℝ) :
    MeasurableSet (testing P K d r) :=
  ((restricted_meas P m r).inter ((lag_meas d).prod MeasurableSet.univ)).preimage
    MeasurableEquiv.prodAssoc.symm.measurable

theorem localDensity_meas (P : Density T) (m : MeasurableSet K) (R d r : ℝ) :
    Measurable (localDensity P K R d r) := fibre_meas _ (testing_meas P m d r)

theorem localDensity_total (P : Density T) (m : MeasurableSet K) (R d r : ℝ) :
    Integrable (localDensity P K R d r) (launches T R) ∧
    (tests T R d).real (restricted P K r) = ∫ l, localDensity P K R d r l ∂launches T R := by
  obtain ⟨i,e⟩ := fibre_fubini (μ:=launches T R) (ν:=sliceLaw T R) (testing_meas P m d r)
  refine ⟨i,?_⟩
  have h := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (launches T R) (times T) (pairs R))
  rw [localDensity,←e,testing,sliceLaw,h.measureReal_preimage
    (((restricted_meas P m r).inter ((lag_meas d).prod MeasurableSet.univ)).nullMeasurableSet)]
  rw [tests,away,observations,Measure.restrict_prod_eq_prod_univ,
    measureReal_restrict_apply (restricted_meas P m r)]

def inRange (R : ℝ) := (univ : Set ℝ) ×ˢ ball (0:R3) R
lemma inRange_meas (R : ℝ) : MeasurableSet (inRange R) := MeasurableSet.univ.prod measurableSet_ball

theorem launches_restrict (T R : ℝ) :
    launches T R = (area T).restrict (inRange R) := by
  rw [area,inRange,← Measure.prod_restrict,Measure.restrict_univ]
  rfl

def level (P : Density T) (K : Set PhasePoint) (R d r A : ℝ) :=
  {l | A ≤ localDensity P K R d r l} ∩ inRange R

theorem level_meas (P : Density T) (m : MeasurableSet K) (R d r A : ℝ) :
    MeasurableSet (level P K R d r A) :=
  (measurableSet_le measurable_const (localDensity_meas P m R d r)).inter (inRange_meas _)

theorem level_volume (P : Density T) (m : MeasurableSet K) (R d r : ℝ) (_ap : 0 < A) :
    (area T) (level P K R d r A) ≠ ⊤ ∧
      A * (area T).real (level P K R d r A) ≤ (tests T R d).real (restricted P K r) := by
  have h := measurableSet_le (measurable_const (a:=A)) (localDensity_meas P m R d r)
  have e : (area T) (level P K R d r A) =
      (launches T R) {l | A ≤ localDensity P K R d r l} := by
    rw [launches_restrict,Measure.restrict_apply h]; rfl
  obtain ⟨i,b⟩ := localDensity_total P m R d r
  rw [measureReal_def,e,b]
  exact ⟨measure_ne_top _ _,mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => measureReal_nonneg) i _⟩

theorem level_power (m : MeasurableSet K) (hp : 0 < p) {α β : ℝ}
    (h : (tests T R d).real (restricted P K r) ≤ C * p^α) :
    (area T).real (level P K R d r (p^β)) ≤ C * p^(α-β) := by
  have e := Real.rpow_pos_of_pos hp β
  apply le_of_mul_le_mul_left _ e
  refine ((level_volume P m R d r e).2.trans h).trans_eq ?_
  rw [mul_left_comm,←Real.rpow_add hp,add_sub_cancel]

theorem two_levels (m : MeasurableSet K) (hp : 0 < p)
    (h : (tests T R d).real (restricted P K r) ≤ C * p^(2.999:ℝ)) :
    (area T).real (level P K R d r (p^(1.98:ℝ))) ≤ C * p^(1.019:ℝ) ∧
    (area T).real (level P K R d r (p^(2.01:ℝ))) ≤ C * p^(0.989:ℝ) := by
  constructor
  · convert level_power (β:=1.98) m hp h using 2
    norm_num
  · convert level_power (β:=2.01) m hp h using 2
    norm_num

end Exceptional
end
end CoulombR12
