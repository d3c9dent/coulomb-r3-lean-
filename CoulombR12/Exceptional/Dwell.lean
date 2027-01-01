import CoulombR12.Exceptional.Joint

/-! Equation (local:twotime). The right side involves the square of
spacetime volume, and the left side is absolute Lebesgue phase volume. -/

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

open Local (localTime localTime_pos)
variable {H : Set SpaceTime}

theorem twice_real (P : Density T) (m : MeasurableSet H) (h : (area T) H ≠ ⊤)
    (dp : 0 < δ) :
    (volume.prod (dates T)) (twice P H δ) ≠ ⊤ ∧
    (volume.prod (dates T)).real (twice P H δ) ≤
      ((14/15:ℝ)*δ)⁻¹ ^ 3 * ((area T).real H)^2 := by
  have i := twice_upper P m dp
  have b : ENNReal.ofReal (((14/15:ℝ)*δ)⁻¹ ^ 3) * ((area T) H)^2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top h)
  refine ⟨ne_top_of_le_ne_top b i,?_⟩
  have r := ENNReal.toReal_mono b i
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_pow] at r
  exact r

theorem time_in_set (P : Density T) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : Set SpaceTime, MeasurableSet H → (area T) H ≠ ⊤ →
      ∀ r : ℝ, 0 < r → MeasurableSet (dwell P H r) ∧ volume (dwell P H r) ≠ ⊤ ∧
        volume.real (dwell P H r) ≤ C * r⁻¹ ^ 5 * ((area T).real H)^2 := by
  obtain ⟨c,cp,g⟩ := separated_lower T (localTime_pos P.m_nonneg)
  refine ⟨((15/14:ℝ)^3 * c⁻¹ ^ 5),by positivity,?_⟩
  intro H m i r rp
  obtain ⟨hn,hu⟩ := twice_real P m i (mul_pos cp rp)
  have a : ∀ z ∈ dwell P H r, (c*r)^2 ≤ fibre (dates T) (twice P H (c*r)) z :=
    fun z e => g _ (track_meas P m z) r rp e
  obtain ⟨f,b⟩ := occupancy_cost (twice_meas P m (c*r)) hn (by positivity) a
  refine ⟨dwell_meas P m r,f,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (c*r)^2 by positivity)
  exact (b.trans hu).trans_eq (by field_simp)

theorem dwell_power (P : Density T) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : Set SpaceTime, MeasurableSet H → (area T) H ≠ ⊤ →
      ∀ (p α β M : ℝ), 0 < p → (area T).real H ≤ M*p^α →
        volume.real (dwell P H (p^β)) ≤ C*M^2*p^(2*α-5*β) := by
  obtain ⟨C,cp,h⟩ := time_in_set P
  refine ⟨C,cp,?_⟩
  intro H m i p α β M pp a
  refine (h H m i _ (Real.rpow_pos_of_pos pp β)).2.2.trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg a 2)
    (by positivity : 0 ≤ C * (p^β)⁻¹ ^ 5)).trans_eq ?_
  rw [mul_pow M,← Real.rpow_neg pp.le,← Real.rpow_mul_natCast pp.le,
    ← Real.rpow_mul_natCast pp.le,show 2*α-5*β = (-β)*↑(5:ℕ)+α*↑(2:ℕ) by push_cast; ring,
    Real.rpow_add pp]
  ring

end Exceptional
end
end CoulombR12
