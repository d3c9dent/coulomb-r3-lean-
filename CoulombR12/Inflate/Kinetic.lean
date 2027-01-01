import CoulombR12.Inflate.Shell

/-! The inverse velocity estimate controls the diameter of every sublevel section. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}

def diameter (K : ℝ) (f : R3 → ℝ) :=
  ∀ u v, Dist.dist u v ≤ K*(f u + f v)

def coefficient (K C : ℝ) := 257 * unitBallVolumeR3 * (4*K*C)^2

lemma coeff_nn (K C : ℝ) : 0 ≤ coefficient K C := by
  unfold coefficient; positivity [unitBallVolumeR3_nonneg]

lemma cost_set (hp : 0 < K) (cp : 0 < C) (D : diameter K f) (R : ℝ) (qp : 0 < q) :
    roughPinVelocityLaw R {u | f u ≤ 2*C*q} ≤ ENNReal.ofReal (coefficient K C * q^2) := by
  by_cases h : ∃ v, f v ≤ 2*C*q
  · obtain ⟨v,hv⟩ := h
    have sub : {u | f u ≤ 2*C*q} ⊆ closedBall v (4*K*C*q) := by
      intro u m
      apply Metric.mem_closedBall.mpr
      exact (D u v).trans ((mul_le_mul_of_nonneg_left (add_le_add
        (show f u ≤ 2*C*q from m) hv) hp.le).trans_eq (by ring))
    refine (measure_mono sub).trans ((roughPinVelocityLaw_ball R v (by positivity)).trans_eq ?_)
    unfold coefficient
    rw [mul_pow,mul_assoc]
    ring_nf
  have z : {u | f u ≤ 2*C*q} = ∅ := eq_empty_of_forall_notMem (fun u a => h ⟨u,a⟩)
  rw [z,measure_empty]
  exact bot_le

lemma test_bound (hp : 0 < K) (cp : 0 < C) (D : diameter K f) (m : Measurable f)
    (R : ℝ) (qp : 0 < q) (xp : 0 ≤ x) :
    (∫⁻ u, test C q x (f u) ∂roughPinVelocityLaw R) ≤
      ENNReal.ofReal (coefficient K C * (x^(5/4:ℝ)*q^2)) := by
  let S := {u | f u ≤ 2*C*q}
  have h : MeasurableSet S := measurableSet_le m measurable_const
  have e : (fun u => test C q x (f u)) = S.indicator (fun _ => lift x) := rfl
  rw [e,lintegral_indicator h,setLIntegral_const]
  refine (mul_le_mul_right (cost_set hp cp D R qp) _).trans_eq ?_
  rw [lift,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end CoulombR12.Inflate
