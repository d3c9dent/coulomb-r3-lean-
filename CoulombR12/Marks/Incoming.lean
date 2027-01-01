import CoulombR12.Marks.Cost
import CoulombR12.Marks.Position

/-! Incoming displacement at the primary minimum. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}

theorem mean {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 s)) (hn : 0 ≤ s) (hu : s ≤ 1)
    (q : 0 < Q) (a : 0 ≤ A) (h : (∫ t in Icc 0 s, f t) ≤ M * Q) :
    (∫ t in Icc 0 s, A * (1 + Q⁻¹*f t)) ≤ A * (1 + M) := by
  have i : IntegrableOn (fun _ => (1:ℝ)) (Icc 0 s) := continuousOn_const.integrableOn_Icc
  rw [integral_const_mul,integral_add i (c.integrableOn_Icc.const_mul _),integral_const_mul,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hn,smul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hu
    ((inv_mul_le_iff₀ q).mpr (h.trans_eq (mul_comm ..)))) a

def price (c K Θ : ℝ) := c⁻¹ * (1+K*Θ) + K

theorem incoming (F : Profile P i j) (o : P.t₁ ≤ 1) (cap : pulseTheta P.N F.p F.Q ≤ M)
    (small : F.ss ≤ 1) :
    weighted (rate P i j) F.tau ≤ radius P.N F.Q * price F.c F.K₂ M := by
  let W := {t : ℝ | |t-F.tau| ≤ F.lag}
  have wm : MeasurableSet W :=
    measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const
  let R := radius P.N F.Q
  have q := F.hQ
  have n := P.hN
  have c := F.hc
  have e : 0 < R := by unfold R radius; positivity
  have cf : ContinuousOn (rate P i j) (Icc 0 P.t₁) := F.law.density 2
  have a : (∫ t in Icc 0 P.t₁, rate P i j t) ≤ F.K₂*M*F.Q :=
    F.law.total.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap F.pos₂.le) q.le)
  have l := mean cf F.law.time o q (div_pos e c).le a
  have cr : ContinuousOn (fun t => R/F.c * (1 + F.Q⁻¹ * rate P i j t)) (Icc 0 P.t₁) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul cf))
  have d := (F.law.cellmass F.hss (measurableSet_Icc.diff wm) sdiff_subset
    (fun t ht => F.law.away ht.1 (le_of_not_ge ht.2))).2.1
  have b : (∫ t in Icc 0 P.t₁ \ W, rate P i j t) ≤ F.K₂ * R :=
    d.trans (mul_le_of_le_one_right (mul_nonneg F.pos₂.le e.le)
      (Real.sqrt_le_one.mpr small))
  refine le_trans (estimate o F.htau cf (fun _ _ => by unfold rate; positivity)
    wm cr (fun _ _ => by unfold rate; positivity) ?_) ?_
  · intro t ht
    have h := F.near t ht.1 ht.2
    have p : F.c*F.Q*(F.tau-t) ≤ P.r i j t := by
      rw [abs_sub_comm] at h
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (le_abs_self _) q.le).trans (le_add_of_nonneg_left F.p_pos.le)) c.le).trans h
    exact point n q (F.hsep _ ht.1) c p
  · refine (add_le_add l b).trans_eq ?_
    change R/F.c*(1+F.K₂*M)+F.K₂*R = R * price F.c F.K₂ M
    unfold price
    ring

end Passages.Marks
end
end CoulombR12
