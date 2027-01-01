import CoulombR12.StageDetails.Previous
import CoulombR12.Insertion.Last

/-! The last scalar loss with the actual graph size and the exponent χ/1000−χ/10. Strict room for the holes follows from the prior choice of epsilon. -/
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

def coefficient (C : ℝ) := 84*gain (2*C)*C+8

lemma coefficient_pos (c : 0 ≤ C) : 0 < coefficient C := by
  unfold coefficient
  positivity [gain_nn c]

lemma holes (ha : 0 ≤ A) (tiny : Scales.Tiny w ε) :
    ∀ᶠ N : ℝ in atTop, holeFee A ε w.α N ≤ N^(-w.α/2) := by
  have h : 2*ε-w.α < -w.α/2 := by linarith [tiny.2.2,min_le_left w.α w.σ,w.ha]
  simpa only [holeFee,pow_one] using log_budget h (show 0 ≤ 32*A by positivity) 1

theorem last (ha : 0 ≤ A) (tiny : Scales.Tiny w ε) (r : ℕ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ m : ℝ, 0 ≤ m →
      finalFee (Scales.params w r) C (feed w.α w.σ N) A ε w.α N m ≤
        coefficient C * (1+m) * N^(-(Scales.params w r).chi/10) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),holes ha tiny] with N hn b m hm
  let p := Scales.params w r
  have h := Scales.limit w r
  have y := mul_le_mul_of_nonneg_left (near_le hn.le hc h) hm
  have pc : 0 < p.chi := by unfold LocalTestParams.chi; positivity [p.hnu_pos]
  have q : feed w.α w.σ N ≤ N^(-p.chi/10) :=
    Real.rpow_le_rpow_of_exponent_le hn.le (by change p.chi/5 ≤ _ at h; linarith)
  have f : holeFee A ε w.α N ≤ N^(-p.chi/10) :=
    b.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by
      change p.chi/5 ≤ _ at h;linarith [(le_min_iff.mp h).1]))
  have u : 2 ≤ coefficient C := by
    have := mul_nonneg (gain_nn hc) hc
    unfold coefficient; linarith
  have v := mul_le_mul_of_nonneg_right u (Real.rpow_nonneg (one_pos.trans hn).le (-p.chi/10))
  unfold finalFee
  unfold p at q f v
  unfold coefficient at v ⊢
  linarith only [y,q,f,v]

theorem last_power (ha : 0 ≤ A) (tiny : Scales.Tiny w ε) (r : ℕ)
    (hc : 0 ≤ C) (hg : 0 ≤ g) (dp : 0 < δ) :
    let p := Scales.params w r
    let D := coefficient C*(1+g)*(1+flat C)
    ∀ᶠ N : ℝ in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ g*Real.log N →
      let η := finalFee p C (feed w.α w.σ N) A ε w.α N m
      N^(p.chi/1000)*(1+flat C)*η ≤ D*Real.log N*N^(p.chi/1000-p.chi/10) ∧
      D*Real.log N*N^(p.chi/1000-p.chi/10) ≤ δ ∧
      2*N^(p.chi/1000)*(1+flat C) ≤ N^(p.chi/500) := by
  intro p D
  have pc : 0 < p.chi := by unfold LocalTestParams.chi; positivity [p.hnu_pos]
  have fp : 0 ≤ flat C := by unfold flat; positivity [gain_nn hc]
  have cp := coefficient_pos hc
  have dn : 0 ≤ D := by unfold D; positivity
  filter_upwards [last ha tiny r hc,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    log_budget (show p.chi/1000-p.chi/10 < 0 by linarith) (div_nonneg dn dp.le) 1,
    Repeat.power (show p.chi/1000 < p.chi/500 by linarith) (show 0 ≤ 2*(1+flat C) by positivity)]
    with N y n l u v m hm h
  have np := one_pos.trans n
  have z : 1+m ≤ (1+g)*Real.log N := by linarith
  rw [pow_one,Real.rpow_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ dp,one_mul] at u
  refine ⟨?_,u,?_⟩
  swap
  · rw [mul_right_comm]
    exact v
  refine (mul_le_mul_of_nonneg_left ((y m hm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z cp.le)
      (Real.rpow_nonneg np.le _))) (by positivity)).trans_eq ?_
  unfold D p
  rw [sub_eq_add_neg,Real.rpow_add np,neg_div]
  ring

end
end CoulombR12.StageDetails
