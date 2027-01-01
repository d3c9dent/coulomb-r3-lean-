import CoulombR12.Mixed.Single
import CoulombR12.Mixed.Nearby
import CoulombR12.Mixed.Separated
import CoulombR3.Section2.RepeatInput

/-! Choice of powers for transfer:mix. Only the first element of
the angular list enters. All thresholds are allowed to depend on A. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
variable {ψ H A D x y : ℝ} {p₀ : LocalTestParams}

structure Fine (p : LocalTestParams) (ψ : ℝ) : Prop where
  fine : p.nu < ψ/10^8
  tiny : ψ < 1/100

theorem Fine.pos (h : Fine p₀ ψ) : 0 < ψ := by linarith [h.fine,p₀.hnu_pos]

def splitScale (N : ℝ) := N ^ (-(1/100000:ℝ))
def light (p : LocalTestParams) (N : ℝ) := N ^ (-2*p.nu)

structure Scale (p : LocalTestParams) (A H ψ C N : ℝ) : Prop where
  old : Scales p A H N
  fine : Fine p ψ
  big : 1 ≤ C
  low : C * N^(-ψ/40) ≤ (light p N)^2 * z p N
  root : C^2 * N^(-ψ/40) ≤ (z p N)^4
  prod : C^2 * N^(ψ/1000) ≤ (Repeat.b N)⁻¹ * (splitScale N ^ 2 * z p N)
  recent : splitScale N * (A * Real.log N * N^(4*p.sigma)) ≤ z p N
  small : light p N * (A * Real.log N * N^p.nu) ≤ z p N

theorem powers (p : LocalTestParams) (fine : Fine p ψ)
    (ha : 0 < A) (hh : 0 < H) (hC : 1 ≤ C) :
    ∀ᶠ N : ℝ in atTop, Scale p A H ψ C N := by
  have cp := zero_lt_one.trans_le hC
  have hψ := fine.pos
  have x := fine.fine
  have hχ : p.chi = p.nu/1000 := rfl
  have ha₁ : -ψ/40 < -2*p.nu * (2:ℕ) + -p.chi/4 := by norm_num; linarith
  have ha₂ : -ψ/40 < -p.chi/4 * (4:ℕ) := by norm_num; linarith
  have ha₃ : ψ/1000 < -(-(1/10000:ℝ)) +
      (-(1/100000:ℝ)*(2:ℕ) + -p.chi/4) := by norm_num; linarith [fine.tiny]
  filter_upwards [scales p ha hh, power ha₁ cp.le,power ha₂ (sq_nonneg C),
      power ha₃ (sq_nonneg C),eventually_log_lt_power (show 0 < p.nu/2 by
        positivity [p.hnu_pos]) ha] with N sc y₁ y₂ y₃ log
  have np : 0 < N := by linarith [sc.three]
  have n : 1 ≤ N := by linarith [sc.three]
  refine ⟨sc,fine,hC,?_,?_,?_,?_,?_⟩
  · unfold light z
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
    exact y₁
  · unfold z
    rw [← Real.rpow_mul_natCast np.le]
    exact y₂
  · unfold splitScale Repeat.b z
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_neg np.le,← Real.rpow_add np,
      ← Real.rpow_add np]
    exact y₃
  · unfold splitScale z
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right log.le
      (Real.rpow_pos_of_pos np _).le) (by positivity)).trans ?_
    rw [← Real.rpow_add np,← Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le n
    have g := p.sigma_le_ten_neg10
    norm_num at g
    linarith [fine.tiny]
  · unfold light z
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right log.le
      (Real.rpow_pos_of_pos np _).le) (by positivity)).trans ?_
    rw [← Real.rpow_add np,← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [p.hnu_pos])

end Passages.Mixed
end
end CoulombR12
