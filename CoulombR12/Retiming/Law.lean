import CoulombR12.Retiming.Bounds

/-! The bounded phase-volume reference is dominated by the ordinary rough law with a fixed constant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

def timeLaw (a T : ℝ) : Measure ℝ := volume.restrict (Icc (-a) T)
def flat (a T : ℝ) : Measure RoughPin := (timeLaw a T).prod volume
def limited (a T R : ℝ) := (flat a T).restrict (univ ×ˢ box R)
def space (R : ℝ) := ProbabilityTheory.cond (volume : Measure R3) (closedBall 0 (2*R))
def constant (R : ℝ) := (volume (closedBall (0:R3) (2*R))).toReal * R

instance time_finite (a T : ℝ) : IsFiniteMeasure (timeLaw a T) := by
  unfold timeLaw; infer_instance
instance flat_sigma (a T : ℝ) : SigmaFinite (flat a T) := by
  unfold flat; infer_instance

lemma limited_eq (a T R : ℝ) :
    limited a T R = (timeLaw a T).prod
      ((volume.restrict (closedBall (0:R3) (2*R))).prod
        (volume.restrict (closedBall (0:R3) R))) := by
  rw [limited,flat,←Measure.prod_restrict,Measure.restrict_univ,Measure.prod_restrict]
  rw [Measure.volume_eq_prod]
  rfl

instance limited_finite (a T R : ℝ) : IsFiniteMeasure (limited a T R) := by
  have m (d : ℝ) : IsFiniteMeasure (volume.restrict (closedBall (0:R3) d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have := m (2*R)
  have := m R
  rw [limited_eq]; infer_instance

lemma spatial (h : 0 < R) : IsProbabilityMeasure (space R) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos volume _ (by positivity)).ne' measure_closedBall_lt_top.ne

lemma space_eq (h : 0 < R) :
    (volume.restrict (closedBall (0:R3) (2*R))) =
      (volume (closedBall (0:R3) (2*R))) • space R := by
  unfold space ProbabilityTheory.cond
  rw [smul_smul,ENNReal.mul_inv_cancel (measure_closedBall_pos volume _ (by positivity)).ne'
    measure_closedBall_lt_top.ne,one_smul]

lemma velocity (h : 0 < R) :
    (volume.restrict (closedBall (0:R3) R)) ≤ ENNReal.ofReal R • roughPinVelocityLaw R := by
  unfold roughPinVelocityLaw
  rw [←withDensity_smul _ (by fun_prop)]
  refine withDensity_one.symm.le.trans (withDensity_mono ?_)
  filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae
    ((volume : Measure R3).ae_ne 0)] with x hx h₀
  change 1 ≤ ENNReal.ofReal R * ENNReal.ofReal ‖x‖⁻¹
  rw [← ENNReal.ofReal_mul h.le]
  apply ENNReal.one_le_ofReal.mpr
  rw [←div_eq_mul_inv]
  exact (one_le_div (norm_pos_iff.mpr h₀)).mpr (mem_closedBall_zero_iff.mp hx)

lemma domination (a T : ℝ) (h : 0 < R) :
    limited a T R ≤ ENNReal.ofReal (constant R) • FreePin.ref a T R (space R) := by
  have p := spatial h
  have w : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total h).trans_lt ENNReal.ofReal_lt_top⟩
  rw [limited_eq,constant,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,FreePin.ref,←Measure.prod_smul_right]
  apply Measure.prod_mono le_rfl
  rw [←smul_smul,←Measure.prod_smul_right,←Measure.prod_smul_left]
  exact Measure.prod_mono (space_eq h).le (velocity h)

end
end CoulombR12.Retiming
