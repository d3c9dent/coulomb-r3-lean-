import CoulombR12.Initial.Split

/-! The conditional fee and the unconditional mass are different
estimates. Their exponents allow an additional union over a third label. -/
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
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

def fineMark (ψ : ℝ) := 0 < ψ ∧ 128*ψ ≤ ud

theorem fineMark.small (p : fineMark ψ) : ψ ≤ ud := by linarith [p.1,p.2]
theorem fineMark.cut (p : fineMark ψ) (l : 1 < N) : cutoff N ψ < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg l
  have v := p.small
  unfold ud at v
  linarith

theorem absorb_pair (h : 0 ≤ A) (k : 0 ≤ C) (p : a < t) (q : b < t) :
    ∀ᶠ n : ℕ in atTop, A * (n:ℝ)^a + C * (n:ℝ)^b ≤ (n:ℝ)^t := by
  let r := max a b
  have u : r < t := max_lt p q
  filter_upwards [Subpower.const (A+C) (t-r) (by linarith),eventually_ge_atTop (1:ℕ)]
    with n v l
  have nl : 1 ≤ (n:ℝ) := by exact_mod_cast l
  have np := zero_lt_one.trans_le nl
  calc
    _ ≤ A * (n:ℝ)^r + C * (n:ℝ)^r := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nl (le_max_left ..)) h)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nl (le_max_right ..)) k)
    _ = (A+C) * (n:ℝ)^r := (add_mul ..).symm
    _ ≤ (n:ℝ)^(t-r) * (n:ℝ)^r := mul_le_mul_of_nonneg_right v (by positivity)
    _ = _ := by rw [← Real.rpow_add np,sub_add_cancel]

theorem net (F : FlowData a T) (p : fineMark ψ) (S : Threshold W (law F.extended))
    (c : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ {J : Set PhasePoint}, Region F S c n J →
      ∀ z, (∫⁻ w, ticketFee F n ψ J (w,z) ∂law F.extended) ≤
        ENNReal.ofReal ((n:ℝ)^(-1-ud)) := by
  have s := p.small
  have u : -5/3+60*ψ < -1-ud := by unfold ud at *; linarith
  have v : saved ψ+ud/4 < -1-ud := by unfold saved; linarith [p.2,ud_pos]
  filter_upwards [weighted_cost F F.hc₀ p.1 s (show 0 < ud/4 by positivity [ud_pos]),
    absorb_pair (toll_nonneg F.extended) zero_le_one u v,eventually_gt_atTop (1:ℕ)]
      with n x y l J e z
  have nl : 1 < (n:ℝ) := by exact_mod_cast l
  have np := zero_lt_one.trans nl
  by_cases g : z ∈ J
  · refine (split_fee F n ψ z e.sub (inner_compact F S n).measurableSet).trans ?_
    have a := slow_payment F.extended z np (p.cut nl)
    have b := x (inner_compact F S n).measurableSet (inner_bound F S n) (e.good z g)
    apply (add_le_add a b).trans
    rw [← ENNReal.ofReal_add (mul_nonneg (toll_nonneg _) (by positivity)) (by positivity)]
    rw [one_mul] at y
    exact ENNReal.ofReal_le_ofReal y
  · have v (w : PhasePoint) : ticketFee F n ψ J (w,z) = 0 :=
      indicator_of_notMem (show (w,z) ∉ ticket F n ψ J from fun h => g h.2.1) _
    simp only [v,lintegral_zero,zero_le]
end
end CoulombR12.Initial
