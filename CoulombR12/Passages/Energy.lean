import CoulombR12.Passages.Constants

/-! The reference date may also be the maximum of the clipped phase
scale, or an occupied date. This argument does not use local injectivity. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T L N Q C D A M R G p q a b s t u η ε τ ℓ r d : ℝ} {P : IsolatedPair}
    {m n k : ℕ} {E I : Set ℝ}
 {B : Bounds}

structure Condition (B : Bounds) (P : IsolatedPair) : Prop where
  one : P.s ≤ 1
  field : P.D₀ = B.D
  ref : ∃ t ∈ Icc 0 P.s, P.phaseScale t = P.Q
  raw : ∀ t ∈ Icc 0 P.s, P.rawPhaseScale t ≤ B.R
  impulse : ∀ tm ∈ Icc 0 P.s, (∀ t ∈ Icc 0 P.s, P.phaseScale t ≤ P.phaseScale tm) →
      (∫ t in (0 : ℝ)..P.s, (P.N * P.r t ^ 2)⁻¹) ≤ B.C * P.phaseScale tm
  small : B.Small P.ε₀

theorem phase_cont (P : IsolatedPair) : ContinuousOn P.phaseScale (Icc 0 P.s) := by
  unfold IsolatedPair.phaseScale IsolatedPair.rawPhaseScale
  exact continuousOn_const.inf ((P.r_cont.add P.hv_cont.norm).add
    ((continuousOn_const.mul P.r_cont).sqrt.inv₀ (fun t ht =>
      (Real.sqrt_pos.2 (mul_pos P.hN (P.r_pos ht))).ne')))

theorem phase_nn (ht : t ∈ Icc 0 P.s) : 0 ≤ P.phaseScale t := by
  unfold IsolatedPair.phaseScale IsolatedPair.rawPhaseScale
  positivity [P.r_pos ht]

namespace Condition

theorem eps (h : Condition B P) : P.ε₀ ≤ 1 := by linarith [h.small.quarter]
theorem qle (h : Condition B P) : P.Q ≤ 1 := by
  obtain ⟨t, _,e⟩ := h.ref
  rw [← e]
  exact min_le_left _ _

theorem energy (h : Condition B P) :
    (∀ t ∈ Icc 0 P.s, B.η * P.Q ^ 2 ≤ P.energyH t) ∧
     ∀ t ∈ Icc 0 P.s, P.energyH t ≤ B.H * P.Q ^ 2 := by
  obtain ⟨v,hv,hq⟩ := h.ref
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨v, hv⟩ (phase_cont P)
  obtain ⟨h₁,h₂⟩ := P.reference_energy_bounds hv B.raw (h.raw v hv) hq h.small.quarter
  have lo := h₁.trans (mul_le_mul_of_nonneg_right B.large (P.energyH_pos hv).le)
  have hi := h₂.trans (mul_le_mul_of_nonneg_right B.guard (sq_nonneg P.Q))
  have hm : P.phaseScale tm ^ 2 ≤ B.C * (P.energyH tm + (P.ε₀ * P.Q) ^ 2) :=
    (P.phaseScale_sq_le_energy htm).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right B.large
        (add_nonneg (P.energyH_pos htm).le (sq_nonneg (P.ε₀ * P.Q))),
        sq_nonneg (P.ε₀ * P.Q), (P.energyH_pos htm).le])
  obtain ⟨_, up, low⟩ := P.energy_comparison_of_reference h.one (phase_nn htm)
    (by linarith [B.large] : 1 ≤ B.C) h.eps hv htm (h.impulse tm htm hmax) lo hi hm
  rw [h.field] at up low
  refine ⟨fun t ht => ?_, up⟩
  rw [Bounds.η, inv_mul_eq_div]
  exact low h.small.energy t ht

theorem phase (h : Condition B P) :
    ∀ t ∈ Icc 0 P.s, P.Q / B.speedFactor ≤ P.phaseScale t ∧
      P.phaseScale t ≤ B.speedFactor * P.Q :=
  P.phaseScale_comparison B.raw B.ep B.hp.le h.eps h.small.square h.raw h.energy.1 h.energy.2

theorem size (h : Condition B P) (ht : t ∈ Icc 0 P.s) :
    ‖P.u t‖ ≤ B.M * P.Q ∧ P.r t ≤ B.M * P.Q := by
  have up := h.energy.2 t ht
  have hinv : 0 ≤ 2 / (P.N * P.r t) := by positivity [P.hN, P.r_pos ht]
  unfold IsolatedPair.energyH at up
  have hM : 2 * B.H ≤ B.M ^ 2 := by unfold Bounds.M; nlinarith [sq_nonneg B.H]
  have hM2 := mul_le_mul_of_nonneg_right hM (sq_nonneg P.Q)
  have hp := (mul_pos B.mp P.hQ).le
  refine ⟨le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hp ?_,
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hp ?_⟩ <;>
    rw [mul_pow] <;> nlinarith only [up, hinv, hM2, mul_nonneg B.hp.le (sq_nonneg P.Q),
      sq_nonneg (P.r t), sq_nonneg ‖P.u t‖]

theorem theta (h : Condition B P) (ht : t ∈ Icc 0 P.s) :
    pulseTheta P.N (P.r t) P.Q ≤ B.H / 2 := by
  have up := h.energy.2 t ht
  have h₁ : 2 / (P.N * P.r t) ≤ B.H * P.Q ^ 2 := by
    unfold IsolatedPair.energyH at up
    linarith only [up, sq_nonneg ‖P.u t‖, sq_nonneg (P.r t)]
  unfold pulseTheta
  have hNr := mul_pos P.hN (P.r_pos ht)
  have hθ : (P.N * P.r t * P.Q ^ 2)⁻¹ = (2 / (P.N * P.r t)) / (2 * P.Q ^ 2) := by
    have := P.hQ.ne'
    field_simp
  rw [one_div,hθ]
  apply (div_le_iff₀ (by positivity [P.hQ] : 0 < 2 * P.Q ^ 2)).2
  linarith only [h₁]

end Condition
end Passages
end
end CoulombR12
