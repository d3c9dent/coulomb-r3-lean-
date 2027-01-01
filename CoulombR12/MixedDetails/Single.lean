import CoulombR12.MixedDetails.Kicks

/-! Divide by the common lower speed scale and retain N^(−a/12) before relaxing to N^(−χ/5). -/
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

variable (p₀ : LocalTestParams)

theorem ratio (hn : 1 ≤ N) (cp : 0 ≤ C)
    (speed : N^(-(1/3:ℝ)) ≤ Q)
    (g : I' ≤ C*N^(-(1/3:ℝ)-p₀.a/6)) :
    I' / Q ≤ C*N^(-p₀.a/6) := by
  have np := zero_lt_one.trans_le hn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  rw [div_le_iff₀ qp]
  refine g.trans (le_trans ?_ (mul_le_mul_of_nonneg_left speed (by positivity)))
  rw [mul_assoc,← Real.rpow_add np]
  exact le_of_eq (by congr 2; ring)

theorem one_side (hn : 1 ≤ N) (cp : 0 ≤ C)
    (speed : N^(-(1/3:ℝ)) ≤ Q) (nn : 0 ≤ I')
    (g : I' ≤ C*N^(-(1/3:ℝ)-p₀.a/6)) (h : I ≤ C*Q) :
    (Real.sqrt (I*I') + I') / Q ≤ 2*C*N^(-p₀.a/12) ∧
    N^(-p₀.a/12) ≤ N^(-p₀.chi/5) := by
  have np := zero_lt_one.trans_le hn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  have r := ratio p₀ hn cp speed g
  have a := Real.rpow_le_rpow_of_exponent_le hn
    (show -p₀.a/6 ≤ -p₀.a/12 by linarith [p₀.a_pos])
  have l : Real.sqrt (I*I') / Q ≤ C * N^(-p₀.a/12) := by
    rw [div_le_iff₀ qp, Real.sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul h ((div_le_iff₀ qp).mp r) nn (by positivity)).trans_eq ?_⟩
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast np.le]
    push_cast
    rw [show -p₀.a/12*2 = -p₀.a/6 by ring]
    ring
  constructor
  · rw [add_div]; linarith only [l,r,mul_le_mul_of_nonneg_left a cp]
  · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [p₀.twelve_chi_le_five_a])

end
end CoulombR12.MixedDetails
