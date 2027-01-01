import CoulombR12.Jump.Outer
import CoulombR12.Jump.Product
import CoulombR12.Jump.Thicken

/-! A large jump followed by an arbitrary duration of classical motion. The loss is exactly nineteen powers of the small parameter. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}

def tariff (P : Density T) (R D : ℝ) :=
  price P R * Branch.price T (speed P D) * (growth P+1)^2 / unitBallVolumeR3^2

theorem tariff_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) :
    0 ≤ tariff P R D := by
  have := price_nn P tn rn
  have := Branch.price_nn tn (dn.trans (speed_le P tn D))
  unfold tariff
  positivity

theorem large (h : σ ∈ Icc 0 T) (dp : 0 < δ) (du : δ ≤ 1)
    (rp : 0 < R) (dn : 0 ≤ D) (pp : 0 < p) (pu : (growth P+1)*p ≤ 1)
    (big : δ^6 ≤ ‖j‖) (f : Branch.Speed Z T D)
    (m : MeasurableSet U) (g : ∀ e ∈ U, e.1 ∈ good k σ R δ)
    (u : ∀ e ∈ U, phase k σ j e ∈ visits P Z σ D p) :
    ((roughPinVelocityLaw R).prod haar) U ≤ ENNReal.ofReal (tariff P R D * p / δ^19) := by
  have tn := h.1.trans h.2
  have a := growth_pos P
  have b := price_nn P tn rp.le
  have c := tariff_nn P tn rp.le dn
  have s := size_pos pp
  have r : p ≤ 1 := le_trans (by nlinarith : p ≤ (growth P+1)*p) pu
  have := Fork.velocity_finite rp
  have v := (endpoint P h f).cost tn (dn.trans (speed_le P tn D)) (by positivity) pu
  rw [← ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr s).ne' ENNReal.ofReal_ne_top]
  refine (thicken m (phase_cont k h j).measurable pp
    (fun _ _ i l w => phase_cost h dp du rp.le pp big i (fun _ e => g _ (l e)) w) v
    (fun e b => survives h f (u e b) r)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have vb : 0 < unitBallVolumeR3 := by
    have q := measure_ball_pos volume (0:R3) zero_lt_one
    rw [Fork.ball_eq _ zero_le_one,one_pow,one_mul] at q
    exact ENNReal.ofReal_pos.mp q
  unfold tariff size
  field_simp


end
end CoulombR12.Jump
