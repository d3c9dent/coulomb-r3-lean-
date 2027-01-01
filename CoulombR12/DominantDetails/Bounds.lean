import CoulombR12.LargeDeflection.Dominant
import CoulombR12.CrudeMark.Spike

/-! All four subpower statements at a common tolerance, with explicit margins for the two weight comparisons. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DominantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open LargeDeflection
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}

def Tight (N η Q D W : ℝ) : Prop :=
  N^(-η) ≤ Q ∧ Q ≤ 1 ∧
  N^(1-η) ≤ effective N Q ∧ effective N Q ≤ N^(1+η) ∧
  N^(1-η) ≤ D ∧ D ≤ N^(1+η) ∧
  N^(1-η) ≤ W ∧ W ≤ N^(1+η)

theorem ranges (nn : 1 ≤ N) (dp : 0 < δ) (l : 5*δ ≤ η)
    (r : Dominant N δ Q D) (u : 0 ≤ W)
    (low : D ≤ N^δ*Q*W) (high : Q*W ≤ N^δ*D) : Tight N η Q D W := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le r.fast
  have j : N^(1-3*δ) ≤ effective N Q := by
    have b := pow_le_pow_left₀ (Real.rpow_nonneg np.le _) r.fast 3
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b np.le)
    rw [←Real.rpow_mul_natCast np.le,mul_comm N,←Real.rpow_add_one np.ne']
    congr 1;push_cast;ring
  have k : effective N Q ≤ N := by
    unfold effective
    exact mul_le_of_le_one_right np.le (pow_le_one₀ qp.le r.speed)
  have a : N^(1-5*δ) ≤ W := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np δ)
    rw [←Real.rpow_add np,show δ+(1-5*δ) = 1-4*δ by ring]
    exact ((r.height np).trans low).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) r.speed) u)
  have b : W ≤ N^(1+3*δ) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np (-δ))
    refine ((mul_le_mul_of_nonneg_right r.fast u).trans high).trans ?_
    refine (mul_le_mul_of_nonneg_left (r.upper np) (by positivity)).trans (le_of_eq ?_)
    rw [←Real.rpow_add np,←Real.rpow_add np]
    congr 1;ring
  have m {x y : ℝ} (h : x ≤ y) : N^x ≤ N^y := Real.rpow_le_rpow_of_exponent_le nn h
  refine ⟨(m (by linarith : -η ≤ -δ)).trans r.fast,r.speed,
    (m (by linarith : 1-η ≤ 1-3*δ)).trans j, k.trans ?_,
    (m (by linarith : 1-η ≤ 1-4*δ)).trans (r.height np),
    (r.upper np).trans (m (by linarith)),(m (by linarith : 1-η ≤ 1-5*δ)).trans a,
    b.trans (m (by linarith))⟩
  exact (Real.rpow_one N).symm.le.trans (m (by linarith))

end
end CoulombR12.DominantDetails
