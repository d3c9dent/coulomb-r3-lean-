import CoulombR3.Section2.RoughPinSections

/-! Two fixed time windows and the singular velocity ball under the unnormalized rough density. Spatial laws may be arbitrary probability measures. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Excisions
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
variable {V : Type*} [Fintype V] {ν : V → Measure RoughPin}
  {ρ : Measure RoughPin} {a T R s t D δ r u : ℝ} {H M : ℝ≥0∞}

def Density (ρ : Measure RoughPin) (H : ℝ≥0∞) (R : ℝ) :=
  ∃ μ : Measure R3, IsProbabilityMeasure μ ∧
    ρ ≤ H • volume.prod (μ.prod (roughPinVelocityLaw R))

def dates (s δ : ℝ) := {p : RoughPin | p.1 ∈ Icc (s-δ) (s+δ)}
def slow (a T u : ℝ) := {p : RoughPin | p.1 ∈ Icc (-a) T ∧ p.2.2 ∈ closedBall 0 u}
def excluded (s δ a T u : ℝ) := dates 0 δ ∪ dates s δ ∪ slow a T u

def coeff (a T R : ℝ) :=
  ENNReal.ofReal (2 * (257 * unitBallVolumeR3 * R^2)) +
  ENNReal.ofReal (T+a) * ENNReal.ofReal (257 * unitBallVolumeR3)

lemma measurable (s δ a T u : ℝ) : MeasurableSet (excluded s δ a T u) := by
  unfold excluded dates slow
  exact ((measurable_fst measurableSet_Icc).union (measurable_fst measurableSet_Icc)).union
    ((measurable_fst measurableSet_Icc).inter ((measurable_snd.comp measurable_snd)
      measurableSet_closedBall))

lemma date (h : Density ρ H R) (p : 0 < R) (a T δ s : ℝ) :
    ρ (dates s δ) ≤ H * coeff a T R * ENNReal.ofReal δ := by
  obtain ⟨μ,pr,d⟩ := h
  refine (roughPin_time_window p d).trans ?_
  rw [show s+δ-(s-δ)=2*δ by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold coeff
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = H * (ENNReal.ofReal 2 * ENNReal.ofReal (257 * unitBallVolumeR3 * R^2)) *
        ENNReal.ofReal δ := by ac_rfl
    _ ≤ _ := by gcongr; exact le_add_right le_rfl

lemma low (h : Density ρ H R) (p : 0 < R) (up : 0 < u) (a T : ℝ) :
    ρ (slow a T u) ≤ H * coeff a T R * ENNReal.ofReal (u^2) := by
  obtain ⟨μ,pr,d⟩ := h
  refine (roughPin_velocity_window p up 0 d).trans ?_
  rw [sub_neg_eq_add,ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 257)
    unitBallVolumeR3_nonneg), ←mul_assoc, mul_assoc H]
  unfold coeff
  exact mul_le_mul_left (mul_le_mul_right (le_add_left le_rfl) H) _

end
end CoulombR12.Excisions
