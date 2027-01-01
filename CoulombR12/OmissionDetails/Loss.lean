import CoulombR12.OmissionDetails.Scale

/-! The two strict margins pay the original rank-one and higher-rank targets. All power losses are charged before removing the bridge count. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OmissionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles
open Filter Asymptotics
variable {n : ℕ} {N p Q w L U C x y τ ψ b δ G G₀ d lam ε r M μ a : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {A : Graph.Settings}
    {B : VlasovBackground} {cal : Calibration B}

def margin (b lam G r δ τ : ℝ) :=
  min (b-12*τ) (2*lam-r-δ-12*G*r-12*τ)

theorem positive (gn : 1 ≤ G) (rn : 0 ≤ r) (dn : 0 ≤ δ) (tn : 0 ≤ τ)
    (short : 10^5*τ < b) (gap : 12*G*r+δ+20*τ < lam/10) :
    0 < margin b lam G r δ τ := by
  have gr := le_mul_of_one_le_left rn gn
  exact lt_min (by linarith) (by linarith)

theorem pay (nn : 1 ≤ N) (tn : 0 ≤ τ) (ln : 0 ≤ lam)
    (rn : 0 ≤ r) (card : G₀ ≤ G) (loss : ε < margin b lam G r δ τ) :
    N^ε * N^(-1-b+2*τ) ≤ N^(-1-10*τ) ∧
    N^ε * N^(-1-2*lam+r+δ) ≤ N^(-1-10*τ-12*r*G₀) ∧
    N^ε * N^(-1-4*lam+r+δ+2*τ) ≤ N^(-1-10*τ-12*r*G₀) := by
  have np := zero_lt_one.trans_le nn
  obtain ⟨l,u⟩ := lt_min_iff.mp loss
  have g := mul_le_mul_of_nonneg_right card rn
  refine ⟨?_,?_,?_⟩ <;> rw [←Real.rpow_add np] <;>
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

theorem direct (nn : 1 ≤ N) (xn : 0 ≤ x) (yn : 2*lam ≤ y) (ln : 0 ≤ lam) :
    N^(-x-b)*N^(-1-y) ≤ N^(-1-b) ∧
    N^(-x+r+δ)*N^(-1-y) ≤ N^(-1-2*lam+r+δ) := by
  have np := zero_lt_one.trans_le nn
  constructor <;> rw [←Real.rpow_add np] <;>
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

theorem held (nn : 1 ≤ N) (dom : y ≤ x) (qp : 0 ≤ Q) (slow : Q ≤ N^(-(2*lam))) (unit : Q ≤ 1) :
    N^(-x-b)*(radius N (max x y) τ*Q)^2 ≤ N^(-1-b+2*τ) ∧
    N^(-x+r+δ)*(radius N (max x y) τ*Q)^2 ≤ N^(-1-4*lam+r+δ+2*τ) := by
  have np := zero_lt_one.trans_le nn
  rw [max_eq_left dom,mul_pow (radius ..),squared np]
  constructor
  · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (Real.rpow_nonneg np.le _) (pow_le_one₀ qp unit)) (Real.rpow_nonneg np.le _)).trans_eq ?_
    rw [←Real.rpow_add np]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ qp slow 2) (Real.rpow_nonneg np.le _)) (Real.rpow_nonneg np.le _)).trans_eq ?_
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np]
  congr 1
  push_cast
  ring

end
end CoulombR12.OmissionDetails
