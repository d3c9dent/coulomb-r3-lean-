import CoulombR12.RetainedForce.Component
import CoulombR12.ClampedField.Radial
import CoulombR12.ClampedField.Split

/-! Integrate the radial majorant on either side of the pin over an arbitrary measurable part of the signed history. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

def weight (s p q t : ℝ) := 1/(p+q*|t-s|)^2

lemma continuous_weight (s : ℝ) (pp : 0 < p) (qp : 0 < q) :
    Continuous (weight s p q) :=
  continuous_const.div
    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)).pow 2)
    (fun t => by change (p+q*|t-s|)^2 ≠ 0;positivity)

lemma radial (hs : s ∈ Icc 0 T) (pp : 0 < p) (qp : 0 < q) :
    (∫ t in Icc 0 T, weight s p q t) ≤ 2/(p*q) := by
  let W := weight 0 p q
  have w : Continuous W := continuous_weight 0 pp qp
  have i (a) (ha : 0 ≤ a) : (∫ u in (0:ℝ)..a,W u) ≤ 1/(p*q) := by
    refine le_trans (le_of_eq ?_) (ClampedField.integrated_sq pp qp ha)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro u h
    dsimp only [W,weight]
    rw [sub_zero,abs_of_nonneg h.1]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hs.1.trans hs.2),
    ClampedField.split_time hs.1 hs.2 _ w w
      (fun t _ => by unfold W weight;rw [sub_zero,abs_sub_comm])
      (fun t _ => by unfold W weight;rw [sub_zero])]
  exact (add_le_add (i _ (sub_nonneg.mpr hs.1)) (i _ (sub_nonneg.mpr hs.2))).trans_eq (by ring)

lemma integrate {S : Set ℝ} {g : ℝ → ℝ}
    (hs : s ∈ Icc 0 T) (pp : 0 < p) (qp : 0 < q)
    (gi : IntegrableOn g S) (ms : MeasurableSet S) (sub : S ⊆ Icc 0 T) (cn : 0 ≤ C)
    (bound : ∀ t ∈ S, g t ≤ C * weight s p q t) :
    (∫ t in S,g t) ≤ C * (2/(p*q)) := by
  have i : IntegrableOn (fun t => C * weight s p q t) (Icc 0 T) :=
    ((continuous_const (y:=C)).mul (continuous_weight s pp qp)).continuousOn.integrableOn_compact isCompact_Icc
  refine (setIntegral_mono_on gi (i.mono_set sub) ms bound).trans
    ((setIntegral_mono_set i (Eventually.of_forall (fun t => ?_)) sub.eventuallySubset).trans ?_)
  · dsimp only [weight];positivity
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (radial hs pp qp) cn

end
end CoulombR12.RetainedForce
