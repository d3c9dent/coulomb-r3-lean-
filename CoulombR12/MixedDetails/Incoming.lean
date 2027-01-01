import CoulombR12.MixedDetails.Prior
import CoulombR3.Section2.PulseWidth

/-! Incoming displacement on the physical path before its minimum. The main interval yields the logarithm and all other cells contribute the secondary peak term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' A B D d x y z : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

open Passages.Marks
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}

lemma density (np : 0 < N) (qp : 0 < Q) (cp : 0 < c) (rp : 0 < R)
    (xp : 0 < x) (h : Q * y ≤ x) (l : c * x ≤ R) :
    y * (N*R^2)⁻¹ ≤ (N*c^2*Q)⁻¹ * x⁻¹ := by
  refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' qp).mpr h)
    (by positivity : 0 ≤ (N*R^2)⁻¹)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos cp xp).le l 2) np.le))
    (div_pos xp qp).le).trans_eq ?_
  field_simp

lemma integral (pp : 0 < p) (qp : 0 < Q) (cp : 0 < c) (np : 0 < N)
    (ht : τ ∈ Icc 0 s) :
    (∫ t in Icc 0 s, (N*c^2*Q)⁻¹ * (p+Q*|t-τ|)⁻¹) ≤
      (2/c^2)*(Real.log (1+Q*s/p)/(N*Q^2)) := by
  have hs := ht.1.trans ht.2
  have h := integral_inv_radius_le_of_radial_law (r:=fun t => p+Q*|t-τ|) pp qp
    zero_lt_one ht (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs (by fun_prop)
    (fun t _ => by rw [one_mul])
  rw [intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc,one_mul] at h
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N*c^2*Q)⁻¹)).trans_eq
    (by field_simp)

theorem incoming_log (F : Profile P i j) (o : P.t₁ ≤ 1) :
    weighted (rate P i j) F.tau ≤
      (2/F.c^2)*(Real.log (1+F.Q*P.t₁/F.p)/(P.N*F.Q^2)) +
      F.K₂ * Passages.radius P.N F.Q * Real.sqrt F.ss := by
  let W := {t : ℝ | |t-F.tau| ≤ F.lag}
  have wm : MeasurableSet W :=
    measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const
  have np := P.hN
  have qp := F.hQ
  have cp := F.hc
  have pp := F.p_pos
  have cf : ContinuousOn (rate P i j) (Icc 0 P.t₁) := F.law.density 2
  have cr : ContinuousOn (fun t => (P.N*F.c^2*F.Q)⁻¹ * (F.p+F.Q*|t-F.tau|)⁻¹)
      (Icc 0 P.t₁) :=
    continuousOn_const.mul ((continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs)).inv₀
        fun t _ => (show F.p+F.Q*|t-F.tau| ≠ 0 by positivity))
  have d := (F.law.cellmass F.hss (measurableSet_Icc.diff wm) sdiff_subset
    (fun t ht => F.law.away ht.1 (le_of_not_ge ht.2))).2.1
  refine le_trans (Marks.estimate o F.htau cf (fun _ _ => by unfold rate; positivity)
    wm cr (fun _ _ => by positivity) ?_) (add_le_add (integral pp qp cp np F.htau) d)
  intro t ht
  refine density np qp cp (F.hsep t ht.1) (by positivity) ?_ (F.near t ht.1 ht.2)
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) qp.le).trans (le_add_of_nonneg_left pp.le)

end
end CoulombR12.MixedDetails
