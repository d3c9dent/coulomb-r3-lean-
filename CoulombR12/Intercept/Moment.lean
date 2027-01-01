import CoulombR12.Intercept.Parts

/-! The absolute first moment along the observed arc uses only its own radial lower bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Intercept
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}
open KeplerVolume (accel)
variable {p Q c T A : ℝ}

lemma separate (np : 0 < N) (qp : 0 < Q) (pp : 0 < p) (cp : 0 < c)
    (lo : c*(p+Q*|t-s|) ≤ ‖x‖) :
    ‖(t-s) • accel N x‖ ≤ 2/(N*c^2*Q) * (p+Q*|t-s|)⁻¹ := by
  have d : 0 < p+Q*|t-s| := by positivity
  rw [accel,norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ 2/N),norm_coulombK]
  calc
    _ ≤ |t-s| * (2/N * ((c*(p+Q*|t-s|))^2)⁻¹) := by gcongr
    _ ≤ _ := by field_simp;linarith

lemma moment (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T)
    (qp : 0 < Q) (pp : 0 < p) (cp : 0 < c)
    (lo : ∀ u ∈ uIcc s t, c*(p+Q*|u-s|) ≤ ‖K.z u‖) :
    ‖K.z t - (t-s) • K.v t‖ ≤ ‖K.z s‖ +
       4 / c^2 * pulseTheta K.N p Q * p * Real.log (1+Q*K.T/p) := by
  let r := fun u => p+Q*|u-s|
  have rp (u : ℝ) : 0 < r u := by unfold r;positivity
  have rc : Continuous r := by unfold r;fun_prop
  have i := ((rc.inv₀ (fun u => (rp u).ne')).continuousOn
      (s:=uIcc s t)).integrableOn_compact (μ:=volume) isCompact_Icc
  have np := K.hN
  let v := fun u => (u-s) • accel K.N (K.z u)
  have av : ContinuousOn (fun r => accel K.N (K.z r)) (Icc 0 K.T) :=
    K.coulombK_z_cont.const_smul (2/K.N)
  have vc : ContinuousOn v (uIcc s t) :=
    (continuousOn_id.sub continuousOn_const).smul (av.mono (uIcc_subset_Icc hs ht))
  have vi := vc.norm.integrableOn_compact (μ:=volume) isCompact_Icc
  have l := integral_inv_radius_le_of_radial_law pp qp zero_lt_one hs
    (uIcc_subset_Icc hs ht (left_mem_Icc.mpr (min_le_max (a:=s) (b:=t))))
    (uIcc_subset_Icc hs ht (right_mem_Icc.mpr (min_le_max (a:=s) (b:=t))))
    (min_le_max (a:=s) (b:=t)) rc.continuousOn (by intro u _;exact (one_mul _).le)
  rw [one_mul, intervalIntegral.integral_of_le min_le_max,←integral_Icc_eq_integral_Ioc] at l
  rw [parts hs ht]
  apply (norm_sub_le ..).trans
  apply add_le_add le_rfl
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  rw [uIoc,← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_mono_on vi (i.const_mul (2/(K.N*c^2*Q))) measurableSet_Icc
    (fun u hu => separate np qp pp cp (lo u hu))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/(K.N*c^2*Q))).trans_eq
    (by unfold pulseTheta;field_simp;ring)

end
end CoulombR12.Intercept
