import CoulombR12.Scattering.Energy

/-! A uniform inverse-time bound on the velocity tail obtained from the virial inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Scattering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open KeplerVolume (state run tendsto_run)
variable {K : KeplerSolution} {N h a b s t u Q H c C p R T : ℝ}
    {x v W : R3} {z : PhasePoint}

def rate (N Q c C : ℝ) := 2 * (2*C/c)^2 / (N*Q^2)

lemma impulse (K : KeplerSolution) (a : ℝ) (ha : a ∈ Icc 0 K.T) :
    dist (K.v K.T) (K.v a) ≤
      2 * ∫ u in a..K.T, (K.N * ‖K.z u‖ ^ 2)⁻¹ := by
  have hn := K.hN
  rw [dist_eq_norm,K.hv_int a ha _ ⟨K.hT,le_rfl⟩]
  refine (intervalIntegral.norm_integral_le_integral_norm ha.2).trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_coulombK,mul_inv,div_eq_mul_inv]
    ring

lemma Scale.side (d : Scale N z Q c C)
    (hp : 0 < H) (pin : ‖z.1‖ ≤ c/(4*C)*H*Q) (ht : H ≤ t) :
    c/(2*C)*Q*t ≤ ‖(travel N z t).1‖ ∧
    dist (travel N z t).2 (travel N z H).2 ≤ rate N Q c C / H := by
  have ht' := hp.le.trans ht
  obtain ⟨K,k,r,m,w⟩ := horizon d.size d.pin ht'
  have e : K.energy 0 = energy N z := by rw [← m,← k];rfl
  have x : (0 : ℝ) ∈ Icc 0 K.T := ⟨le_rfl,K.hT⟩
  have y : H ∈ Icc 0 K.T := ⟨hp.le,ht.trans_eq r.symm⟩
  have p := norm_pos_iff.mpr d.pin
  have u (l : ℝ) (hl : l ∈ Icc 0 K.T) : ‖K.v l‖ ≤ C*Q :=
    (K.norm_v_le_sqrt_energy x hl).trans (by rw [e]; exact d.upper)
  have b := K.lemma_2_3_hardpredict_side_right x hp d.speed p d.low d.high
    (show (0:ℝ) ≤ 1 by norm_num) d.compare (by rw [e]; exact d.lower) u
    (by rw [one_mul,← m];exact le_rfl) (by rwa [one_mul]) (by rw [zero_add]; exact y.2)
  rw [zero_add] at b
  rw [w t ⟨ht',le_rfl⟩,w H ⟨hp.le,ht⟩,← r]
  refine ⟨by simpa only [sub_zero,state] using (b.1 K.T ⟨y.2,le_rfl⟩).1,?_⟩
  exact (impulse K H y).trans ((mul_le_mul_of_nonneg_left b.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [k,rate];simp only [div_eq_mul_inv,mul_inv];ring))

end
end CoulombR12.Scattering
