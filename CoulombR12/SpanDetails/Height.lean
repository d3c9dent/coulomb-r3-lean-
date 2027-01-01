import CoulombR12.CyclePowers.Height

/-! Physical primary height and lower dyadic radius of the isolated edge at high speed, with an explicit logarithmic loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open Passages Passages.Angles
variable {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground} {cal : Calibration B}
    {f : Profile P e.left e.right}

theorem height (A : Graph.Settings) (n₃ : 3 ≤ P.N) (m : CoreEstimate.Match cal f)
    (kp : 0 < K) (hi : P.N^M ≤ K * Dates.mass B A e)
    (floor : P.N^(-32*μ₁) ≤ 2*f.Q) :
    P.N^(M-32*μ₁) ≤ 2*K*Dates.cost cal A*Real.log P.N*primary e := by
  have h : Dates.mass B A e ≤ Dates.cost cal A * Real.log P.N * f.Wscale := by
    rw [Profile.Wscale,m.speed]
    exact Dates.mass_upper A n₃ (CyclePowers.applied m)
  have eq : f.Dscale = primary e := by rw [f.peak_eq,m.speed];rfl
  rw [sub_eq_add_neg,Real.rpow_add P.hN,← neg_mul,← eq,f.Dscale_eq]
  have upper := hi.trans (mul_le_mul_of_nonneg_left h kp.le)
  refine (mul_le_mul upper floor (by positivity [P.hN])
    (le_trans (by positivity [P.hN]) upper)).trans_eq ?_
  ring

/-- Fix the lower dyadic representative once for the measured minimum.
The constant in the small-angle condition can increase by a factor two. -/
theorem minimum (m : CoreEstimate.Match cal f) (z : angle e ≤ P.N^(-2*ι₀)) :
    ∃ k : ℤ, (2:ℝ)^k ≤ P.r e.left e.right f.tau ∧ P.r e.left e.right f.tau < 2*(2:ℝ)^k ∧
      (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right f.tau ≤ P.r e.left e.right t) ∧
      1/(P.N*2^k*f.Q^2) ≤ 2*P.N^(-2*ι₀) := by
  obtain ⟨k,a,b⟩ := exists_mem_Ico_zpow f.p_pos (by norm_num : (1:ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] at b
  refine ⟨k,a,b,fun t ht => f.law.minimum ht,?_⟩
  have d := CyclePowers.angle_of m z
  unfold pulseTheta at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
  have p := P.hN
  have q := f.hQ
  have l := f.p_pos
  field_simp
  linarith

end
end CoulombR12.SpanDetails
