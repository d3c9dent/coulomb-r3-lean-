import CoulombR12.StageDetails.Previous

/-! Weak and synchronized costs, and the exact maximum for the optional prescribed insertion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Coordinates Passages
open PinMoment (log_budget)
variable {n i j r : ℕ} {w : Coordinates.Range} {B : VlasovBackground}
    {N A a b α σ δ ε η K C g X P E M : ℝ} {p : LocalTestParams}

theorem simple (A a m N : ℝ) :
    cheap A a N = 16*A*Real.log N*N^(-a) ∧ batch m a N = 4*m*N^(-3*a/2) := by
  unfold cheap batch
  constructor <;> ring

theorem prescribed (w : Coordinates.Range) (u : Graph.Settings) (hn : 1 ≤ N) :
    extra (Insertion.power w u) N =
      16*max (N^(-w.p.a/2)) (N^(-u.ψ/200)) ∧
    extra (Insertion.power w u) N ≤ 16*(N^(-w.p.a/2)+N^(-u.ψ/200)) := by
  have h : N^(-Insertion.power w u/2) = max (N^(-w.p.a/2)) (N^(-u.ψ/200)) := by
    unfold Insertion.power
    rcases le_total w.p.a (u.ψ/100) with m|m
    · rw [min_eq_left m,max_eq_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith))]
    rw [min_eq_right m,show -(u.ψ/100)/2 = -u.ψ/200 by ring,
      max_eq_right (Real.rpow_le_rpow_of_exponent_le hn (by linarith))]
  have np := one_pos.trans_le hn
  unfold extra
  rw [h]
  refine ⟨by ring,?_⟩
  have m : max (N^(-w.p.a/2)) (N^(-u.ψ/200)) ≤ N^(-w.p.a/2)+N^(-u.ψ/200) :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  linarith only [m]

theorem first_two (hp : 0 < a) (ha : 0 ≤ A) (hg : 0 ≤ g) (dp : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ X, 0 ≤ X → X ≤ N^(a/100) →
      X*cheap A a N ≤ δ ∧ ∀ m : ℝ, 0 ≤ m → m ≤ g → X*batch m a N ≤ δ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),log_budget (show a/100+ -a < 0 by linarith)
    (show 0 ≤ 16*A/δ by positivity) 1,vanish (show a/100+ -3*a/2 < 0 by linarith)
      (show 0 ≤ 4*g by positivity) dp] with N hn x y X _ h
  have np := one_pos.trans hn
  have lp := Real.log_pos hn
  rw [pow_one,Real.rpow_add np,Real.rpow_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ dp,one_mul] at x
  rw [Real.rpow_add np] at y
  refine ⟨?_,?_⟩
  · rw [(simple A a 0 N).1]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (by linarith only [x])
  intro m hm mg
  rw [(simple A a m N).2]
  calc
    _ ≤ N^(a/100)*(4*g*N^(-3*a/2)) := by gcongr
    _ ≤ δ := by linarith only [y]

end
end CoulombR12.StageDetails
