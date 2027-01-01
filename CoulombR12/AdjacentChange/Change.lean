import CoulombR12.PhysicalClamp.Accuracy
import CoulombR12.Returns.Mass

/-! Control each effective velocity on either arm. The relative change is small on the Q scale and each change is o(s_N). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AdjacentChange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open ClampedField
open Returns (Threshold)
open scoped Interval
variable {N C ε M H T c q p u σ t l r v a K : ℝ} {R : Scale}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {f : Profile P e.left e.right} {cal : Calibration B}

lemma change (d : 0 ≤ H) (y : R3) (h : R.small ≤ 1/4)
    (hs : σ ∈ Icc 0 H) (ht : t ≤ H) (w : R3) :
    ‖R.change d y h σ t w‖ ≤ R.impulse := by
  rw [R.change_eq d y h hs.1]
  rcases le_total σ (max t 0) with p|p
  · rw [R.rate_after d y h p]
    exact R.impulse_norm d y h ⟨sub_nonneg.mpr p,
      (sub_le_self _ hs.1).trans (max_le ht d)⟩ w
  · rw [R.rate_before d y h p,norm_neg]
    exact R.impulse_norm d y h ⟨sub_nonneg.mpr p,
      (sub_le_self _ (le_max_right ..)).trans hs.2⟩ (-w)

lemma velocities (d : 0 ≤ H) (y : R3) (h : R.small ≤ 1/4)
    (hs : σ ∈ Icc 0 H) (hl : l ≤ H) (hr : r ≤ H) (w : R3 × R3) :
    ‖R.effective d y h σ l r w - w‖ ≤ R.impulse ∧
    ‖(R.effective d y h σ l r w).1 - (R.effective d y h σ l r w).2 -
      (w.1-w.2)‖ ≤ 2*R.impulse := by
  have a := change d y h hs hl (w.1-w.2)
  have b := change d y h hs hr (w.1-w.2)
  let z := R.effective d y h σ l r w
  have v : ‖z-w‖ ≤ R.impulse := by
    unfold z
    rw [R.eff_eq,sub_right_comm,sub_self,zero_sub,norm_neg,Scale.offset,Prod.norm_def,
      norm_neg]
    exact max_le a b
  refine ⟨v,?_⟩
  change ‖z.1-z.2-(w.1-w.2)‖ ≤ _
  rw [show z.1-z.2-(w.1-w.2) = (z-w).1-(z-w).2 by
    simp only [Prod.fst_sub,Prod.snd_sub];abel,two_mul]
  rw [Prod.norm_def] at v
  exact (norm_sub_le ..).trans (add_le_add (max_le_iff.mp v).1 (max_le_iff.mp v).2)

lemma angle_cost (h : 1/(R.n*R.p*R.q^2) ≤ 8*R.n^(-2*ι₀)) :
    R.impulse ≤ (32/R.c^2)*R.q*R.n^(-2*ι₀) := by
  have a := R.hn
  have b := R.hp
  have s := R.hq
  have k := R.hc
  rw [Scale.impulse,Scale.major]
  calc
    _ = (4/R.c^2)*R.q*(1/(R.n*R.p*R.q^2)) := by field_simp
    _ ≤ (4/R.c^2)*R.q*(8*R.n^(-2*ι₀)) := by gcongr
    _ = _ := by ring

theorem initial {W : Returns.Weights} {ν : Measure PhasePoint} (S : Threshold W ν)
    (c ε : ℝ) (cp : 0 < c) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Scale, R.n = n → R.c = c → R.q ≤ 1 →
      1/(R.n*R.p*R.q^2) ≤ 8*R.n^(-2*ι₀) → R.impulse ≤ ε*S.s n := by
  filter_upwards [S.slow ι₀ CyclePowers.angles,
    tendsto_natCast_atTop_atTop.eventually (Route.constants ((32/c^2)/ε) (by positivity)
      (show -2*ι₀ < -ι₀ by linarith [CyclePowers.angles]))] with n m v R rn rc qn h
  change (S.s n)⁻¹ ≤ (n:ℝ)^ι₀ at m
  have b := (inv_le_iff_one_le_mul₀ (S.pos n)).mp m
  have np : 0 < (n:ℝ) := rn ▸ R.hn
  have a : (n:ℝ)^(-ι₀) ≤ S.s n := by
    rw [Real.rpow_neg np.le,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [b]
  rw [div_mul_eq_mul_div,div_le_iff₀ ep] at v
  refine (angle_cost h).trans ?_
  rw [rn,rc]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) qn)
    (by positivity : 0 ≤ (n:ℝ)^(-2*ι₀))).trans
      (v.trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_left a ep.le)))

end
end CoulombR12.AdjacentChange
