import CoulombR12.Passages.Profile

/-! Dimensionless peak, duration, deflection, and effective pair
parameter. The force identity is exact even at zero. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages


def effective (N Q : ℝ) := N * Q ^ 3
def radius (N Q : ℝ) := (Real.sqrt N)⁻¹ / Real.sqrt Q

lemma radius_sq {N Q : ℝ} (n : 0 < N) (q : 0 < Q) :
    radius N Q ^ 2 = (N * Q)⁻¹ := by
  rw [radius,div_pow,inv_pow,Real.sq_sqrt n.le,Real.sq_sqrt q.le,div_eq_mul_inv,mul_inv]

lemma radius_res {N Q : ℝ} (n : 0 < N) (q : 0 < Q) :
    radius N Q = Q / Real.sqrt (effective N Q) := by
  apply (sq_eq_sq₀ (by unfold radius; positivity) (by positivity)).mp
  rw [radius_sq n q,div_pow,Real.sq_sqrt (by unfold effective; positivity),effective]
  field_simp

theorem scaled_force {N Q : ℝ} (hq : 0 < Q) (y : R3) :
    Q⁻¹ • ((2 / N) • coulombK y) =
      (2 / effective N Q) • coulombK (Q⁻¹ • y) := by
  simp only [coulombK, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),smul_smul,
    effective,div_eq_mul_inv,mul_pow,mul_inv,inv_pow,inv_inv]
  congr 1
  field_simp

namespace Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : Profile P i j)

theorem relations :
    F.p = radius P.N F.Q / Real.sqrt F.Dscale ∧
    F.h = (Real.sqrt (effective P.N F.Q * F.Dscale))⁻¹ ∧
    pulseTheta P.N F.p F.Q = Real.sqrt (F.Dscale / effective P.N F.Q) := by
  have np := P.hN
  have qp := F.hQ
  have pp := F.p_pos
  have dp := F.Dscale_pos
  have ep : 0 < effective P.N F.Q := by unfold effective; positivity
  refine ⟨?_,?_,?_⟩
  · apply (sq_eq_sq₀ pp.le (by unfold radius; positivity)).mp
    rw [div_pow,radius_sq np qp,Real.sq_sqrt dp.le,Dscale]
    field_simp
  · apply (sq_eq_sq₀ F.h_pos.le (by positivity)).mp
    rw [inv_pow,Real.sq_sqrt (by positivity),effective,Dscale,Profile.h]
    field_simp
  · apply (sq_eq_sq₀ (by unfold pulseTheta; positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),pulseTheta,Dscale,effective]
    field_simp

theorem deflection {Θ : ℝ} (l : pulseTheta P.N F.p F.Q ≤ Θ) :
    F.Dscale ≤ Θ^2 * effective P.N F.Q := by
  rw [F.relations.2.2] at l
  have e : 0 < effective P.N F.Q := by unfold effective; positivity [P.hN,F.hQ]
  have j := pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2
  rw [Real.sq_sqrt (div_nonneg F.Dscale_pos.le e.le)] at j
  exact (div_le_iff₀ e).mp j

end Profile
end Passages
end
end CoulombR12
