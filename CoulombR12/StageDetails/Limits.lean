import CoulombR12.StageDetails.Rate

/-! The ordinary-edge response and logarithmic remainder for arbitrary tolerances, specialized to the block convention used by the main proof. -/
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

theorem limits (ha : 0 < a) (hb : a < b) (bs : b ≤ σ/2000)
    (kn : 0 ≤ K) (cn : 0 ≤ C) (dp : 0 < δ) :
    ∀ᶠ N : ℝ in atTop,
      (1+K)*C*Real.log N^2*N^(3*a/100+2*b-σ) ≤ δ ∧
      2*(1+K)*Real.log N*N^(2*a/100+b) ≤ N^(2*b) := by
  filter_upwards [log_budget (show 3*a/100+2*b-σ < 0 by linarith)
      (show 0 ≤ (1+K)*C/δ by positivity) 2,
    log_budget (show 2*a/100+b < 2*b by linarith)
      (show 0 ≤ 2*(1+K) by positivity) 1] with N l u
  rw [Real.rpow_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ dp,one_mul] at l
  rw [pow_one] at u
  exact ⟨l,u⟩

theorem ordinary (ha : 0 < a) (hb : a < b) (bs : b ≤ σ/2000)
    (kn : 0 ≤ K) (cn : 0 ≤ C) (dp : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ X P η : ℝ,
      X ≤ N^(a/100) → 0 ≤ P → 0 ≤ η →
      P ≤ K*X*(Real.log N*N^b) → η ≤ C*X*(Real.log N*N^b)*N^(-σ) →
      X*(1+P)*η ≤ δ ∧ 2*X*(1+P) ≤ N^(2*b) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (1:ℝ),limits ha hb bs kn cn dp] with N hl hn h X P η x p e u v
  have y := rate hl hn ha hb x p e kn cn u v
  exact ⟨y.1.trans h.1,y.2.trans h.2⟩

theorem block (w : Coordinates.Range) (r i : ℕ) (ha : 0 ≤ A) (dp : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ X : ℝ, 0 ≤ X → X ≤ N^(Scales.lo w r i/100) →
      let P := prior A (Scales.hi w r i) X N
      let η := Coordinates.delay A (Scales.hi w r i) X w.σ N
      X*(1+P)*η ≤ δ ∧ 2*X*(1+P) ≤ N^(2*Scales.hi w r i) := by
  obtain ⟨x,y,z⟩ := exponents w r i
  filter_upwards [eventually_gt_atTop (1:ℝ),
    ordinary x y z.le (show 0 ≤ 16*A by positivity) (show 0 ≤ 256*A by positivity) dp]
    with N hn h X hx xu
  have np := one_pos.trans hn
  have hp := Real.log_pos hn
  exact h X _ _ xu (by unfold prior; positivity) (by unfold Coordinates.delay;positivity)
    (by unfold prior;exact le_of_eq (by ring)) (by unfold Coordinates.delay;exact le_of_eq (by ring))

end
end CoulombR12.StageDetails
