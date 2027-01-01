import CoulombR12.PairKernel.Reward

/-! Use the actual initial atom and calibrated physical mass, without replacing the logarithm by a power of N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles
open PairKernel
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {B : VlasovBackground}
    {cal : Calibration B}

def cost (A N μ : ℝ) := N^(-(1/2:ℝ)) * N^(-μ/2) / Real.sqrt (A*Real.log N)

theorem cost_sq (np : 0 < N) (ap : 0 < C) (lp : 0 < Real.log N) (μ : ℝ) :
    cost C N μ ^ 2 = (N*(C*Real.log N*N^μ))⁻¹ := by
  unfold cost
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),
    ←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  rw [show (-(1/2:ℝ))*↑(2:ℕ) + -μ/2*↑(2:ℕ) = -(1+μ) by push_cast;ring,
    Real.rpow_neg np.le,Real.rpow_add np,Real.rpow_one]
  ring

theorem from_atom (np : 0 < N) (ap : 0 < C) (lp : 0 < Real.log N) (rp : 0 < R)
    (qp : 0 < Q) (z : (N * R^2 * Q^2)⁻¹ ≤ C*Real.log N*N^μ) :
    cost C N μ ≤ R*Q := by
  have y := inv_anti₀ (by positivity : 0 < (N * R^2 * Q^2)⁻¹) z
  rw [inv_inv] at y
  apply le_of_sq_le_sq _ (mul_pos rp qp).le
  rw [cost_sq np ap lp,mul_inv,mul_pow]
  exact (inv_mul_le_iff₀ np).mpr (y.trans_eq (by ring))

theorem initial (h : Facts B w A cal P) (he : Light B A μ e) :
    cost A.A P.N μ ≤ P.r e.left e.right 0 * e.initialScale ∧
    P.r e.left e.right 0 * e.initialScale ≤ raw B w * e.initialScale^2 := by
  have lp := log_pos_of_three_le h.setup.n₃
  refine ⟨from_atom P.hN A.ap lp (h.sep e 0 h.start) (h.pq e)
    ((h.initial e).trans (mul_le_mul_of_nonneg_left he (mul_pos A.ap lp).le)),?_⟩
  have r : P.r e.left e.right 0 ≤ raw B w * e.initialScale :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      (h.raw_le e.left e.right e.property.2.2 0 h.start)
  rw [sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right r (h.pq e).le

theorem at_impact (h : Facts B w A cal P) (he : Light B A μ e) (a : cal.Applies e) :
    cost (A.A/cal.lower) P.N μ ≤ impact e * e.initialScale := by
  have t := cal.lower_bound A.ap A.tp h.setup.n₃ e a
  obtain ⟨G,q',_⟩ := a
  have lp := log_pos_of_three_le h.setup.n₃
  rw [Angles.from_weight G q',Profile.Wscale,q',pulseAmp,one_div,inv_mul_eq_div,
    div_mul_eq_mul_div,div_le_iff₀ (mul_pos A.ap lp),
    mul_comm cal.lower,←le_div_iff₀ cal.lp] at t
  refine from_atom P.hN (div_pos A.ap cal.lp) lp G.p_pos (h.pq e)
    (t.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity [A.ap,cal.lp]))))
  change mass B A e * _ / _ ≤ _
  exact le_of_eq (by ring)

end
end CoulombR12.LightDetails
