import CoulombR12.Returns.Flights

/-! Initial mass, elastic scattering and the weighted return integral.
The integral in (M) takes values in the extended nonnegative reals,
so that zeros of θ have the required infinite inverse weight.
Both signs of t − s occur in (W). -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns

structure Weights where
  θ : PhasePoint → ℝ
  Γ : PhasePoint → ℝ
  θ_lip : LocallyLipschitz θ
  Γ_lip : LocallyLipschitz Γ
  θ_nn : ∀ z, 0 ≤ θ z
  order : ∀ z, θ z ≤ Γ z
  Γ_le : ∀ z, Γ z ≤ 1

variable {T R d k r : ℝ} (W : Weights) (P : Density T)

theorem Weights.Γ_nn (z : PhasePoint) : 0 ≤ W.Γ z := (W.θ_nn z).trans (W.order z)
theorem Weights.θ_le (z : PhasePoint) : W.θ z ≤ 1 := (W.order z).trans (W.Γ_le z)

def massCondition (μ : Measure PhasePoint) : Prop :=
  ∀ A : ℝ, 0 < A → (∫⁻ z, (ENNReal.ofReal (W.θ z)) ^ (-A) ∂μ) < ⊤

def scattering (v w u u' : R3) : Prop := v + w = u + u' ∧ ‖v-w‖ = ‖u-u'‖

def elasticCondition : Prop :=
  ∀ R : ℝ, 0 < R → ∃ c b : ℝ, 0 < c ∧ 1 ≤ b ∧
    ∀ s ∈ Icc 0 T, ∀ x v w u u' : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → ‖w‖ ≤ R →
      ‖u‖ ≤ R → ‖u'‖ ≤ R → scattering v w u u' →
      c * (min (W.θ (pre P (s,x) v)) (W.θ (pre P (s,x) w))) ^ b ≤
        max (W.Γ (pre P (s,x) u)) (W.Γ (pre P (s,x) u'))

def times (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)
def velocities (R : ℝ) : Measure R3 := volume.restrict (ball 0 R)
def launches (T R : ℝ) : Measure Launch := (times T).prod (velocities R)
def observations (T R : ℝ) : Measure Observation := (launches T R).prod (times T)
def lag (d : ℝ) := {q : Observation | d ≤ |q.2-q.1.1|}
def away (T R d : ℝ) : Measure Observation := (observations T R).restrict (lag d)
abbrev Pair := R3 × R3
def pairs (R : ℝ) : Measure Pair := (velocities R).prod (velocities R)
abbrev Test := Observation × Pair
def tests (T R d : ℝ) : Measure Test := (away T R d).prod (pairs R)

instance finiteTimes : IsFiniteMeasure (times T) :=
  ⟨by rw [times,Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
instance finiteVelocities : IsFiniteMeasure (velocities R) :=
  ⟨by rw [velocities,Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
instance finiteLaunches : IsFiniteMeasure (launches T R) := by unfold launches; infer_instance
instance finiteObservations : IsFiniteMeasure (observations T R) := by unfold observations; infer_instance
instance finiteAway : IsFiniteMeasure (away T R d) := by unfold away; infer_instance
instance finitePairs : IsFiniteMeasure (pairs R) := by unfold pairs; infer_instance
instance finiteTests : IsFiniteMeasure (tests T R d) := by unfold tests; infer_instance

theorem lag_meas (d : ℝ) : MeasurableSet (lag d) :=
  measurableSet_le measurable_const (by fun_prop)

def hit (r : ℝ) := {a : Test | dist (pos P a.1 a.2.1) (pos P a.1 a.2.2) ≤ r}
def pairWeight (k : ℝ) (a : Test) :=
  (W.Γ (pre P a.1.1 a.2.1) * W.Γ (pre P a.1.1 a.2.2)) ^ k

def weighted (R d k r : ℝ) :=
  ∫ a in hit P r, pairWeight W P k a ∂tests T R d

/-- (W). The exponent k is fixed before the radius is quantified. -/
def returnCondition : Prop := ∀ R d η : ℝ, 0 < R → 0 < d → 0 < η →
  ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < 1 →
    weighted W P R d k r ≤ C * r ^ (3-η)

structure Hypotheses : Prop where
  mass : massCondition W (phaseDensity (P.f 0))
  elastic : elasticCondition W P
  returns : returnCondition W P

theorem hit_closed (r : ℝ) : IsClosed (hit P r) :=
  isClosed_le ((pos_cont P continuous_fst continuous_snd.fst).dist
    (pos_cont P continuous_fst continuous_snd.snd)) continuous_const

theorem weight_meas (k : ℝ) : Measurable (pairWeight W P k) := by
  have g := W.Γ_lip.continuous
  have a : Continuous (fun a : Test => W.Γ (pre P a.1.1 a.2.1)) :=
    g.comp (pre_cont P continuous_fst.fst continuous_snd.fst)
  have b : Continuous (fun a : Test => W.Γ (pre P a.1.1 a.2.2)) :=
    g.comp (pre_cont P continuous_fst.fst continuous_snd.snd)
  exact (a.mul b).measurable.pow measurable_const

theorem weight_nn (k : ℝ) (a : Test) : 0 ≤ pairWeight W P k a :=
  Real.rpow_nonneg (mul_nonneg (W.Γ_nn _) (W.Γ_nn _)) _

theorem weight_bound (hk : 0 ≤ k) (a : Test) : pairWeight W P k a ≤ 1 :=
  Real.rpow_le_one (mul_nonneg (W.Γ_nn _) (W.Γ_nn _))
    (((mul_le_mul_of_nonneg_right (W.Γ_le _) (W.Γ_nn _)).trans_eq (one_mul _)).trans (W.Γ_le _)) hk

theorem weight_integrable (hk : 0 ≤ k) (R d : ℝ) :
    Integrable (pairWeight W P k) (tests T R d) :=
  (integrable_const (1:ℝ)).mono (weight_meas W P k).aestronglyMeasurable
    (Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (weight_nn W P k a),norm_one]
      exact weight_bound W P hk a)

end Returns
end
end CoulombR12
