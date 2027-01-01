import CoulombR12.Initial.Volume
import CoulombR12.Launch.Cap

/-! Uniform radii for the forecast marks. Q is the left endpoint
of a dyadic bin, including the potential term. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

theorem cutoff_pos (n : 0 < N) (ψ : ℝ) : 0 < cutoff N ψ := Real.rpow_pos_of_pos n _

theorem wide_sq (n : 0 < N) (qp : 0 < Q) (ψ : ℝ) :
    wide N ψ Q ^ 2 = N^(-1+2*ψ) / Q := by
  rw [wide,mul_pow,radius_sq n qp,← Real.rpow_mul_natCast n.le,
    Real.rpow_add n,Real.rpow_neg_one]
  push_cast
  rw [mul_comm ψ]
  field_simp

theorem wide_flip {q : ℝ} (n : 0 < N) (p : 0 < Q) (le : Q ≤ q) (ψ : ℝ) :
    wide N ψ q ≤ wide N ψ Q := by
  unfold wide Passages.radius
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr p)
      (Real.sqrt_le_sqrt le)) (by positivity)

theorem wide_control (n : 1 ≤ N) (p : 0 < ψ) (l : cutoff N ψ ≤ Q) (u : Q ≤ 1) :
    N^(-(1:ℝ)) ≤ wide N ψ Q ∧ wide N ψ Q ≤ Q := by
  have np := zero_lt_one.trans_le n
  have qp := (cutoff_pos np ψ).trans_le l
  have wp := wide_pos (d:=ψ) np qp
  constructor
  · apply le_of_sq_le_sq _ wp.le
    rw [wide_sq np qp,← Real.rpow_mul_natCast np.le]
    exact (Real.rpow_le_rpow_of_exponent_le n (by push_cast; linarith :
        -(1:ℝ) * ↑(2:ℕ) ≤ -1+2*ψ)).trans (le_div_self (by positivity) qp u)
  · apply le_of_sq_le_sq _ qp.le
    rw [wide_sq np qp,div_le_iff₀ qp,←pow_succ]
    have h := pow_le_pow_left₀ (cutoff_pos np ψ).le l 3
    rw [cutoff,← Real.rpow_mul_natCast np.le] at h
    exact (Real.rpow_le_rpow_of_exponent_le n (by push_cast; linarith)).trans h

theorem wide_four (n : 0 < N) (qp : 0 < Q) (ψ η R : ℝ) :
    N^η * (4*R*Q)^2 * wide N ψ Q ^ 2 * wide N ψ Q ^ 2 =
      (4*R)^2 * N^(-2+4*ψ+η) := by
  rw [wide_sq n qp,show -2+4*ψ+η = η+(-1+2*ψ)+(-1+2*ψ) by ring,
    Real.rpow_add n (η+(-1+2*ψ)) _,Real.rpow_add n η _]
  field_simp

theorem distance (rh : 1 ≤ R) (xk : x ∈ closedBall 0 R) (zk : z ∈ closedBall 0 R)
    (h : speed N x z < 2*Q) : dist x z ≤ 4*R*Q := by
  have g : gap x z ≤ gap x z + (Real.sqrt (N*‖x.1-z.1‖))⁻¹ :=
    le_add_of_nonneg_right (by positivity)
  rcases min_lt_iff.mp h with h|h
  · have d := dist_triangle x 0 z
    rw [dist_comm 0 z] at d
    exact (d.trans (add_le_add xk zk)).trans (by nlinarith)
  · have p : 0 ≤ 2*Q := le_trans (by unfold gap; positivity) (g.trans h.le)
    have m : dist x z ≤ gap x z := by
      rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    exact m.trans (g.trans (h.le.trans (by nlinarith)))

end
end CoulombR12.Initial
