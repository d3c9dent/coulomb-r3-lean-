import CoulombR12.LaunchScales.Room
import CoulombR12.Returns.Restriction

/-! An exponent gap dominates arbitrary fixed logarithmic losses even for bins varying with the sample size. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Filter Asymptotics
variable {n m : ℕ} {x τ C ψ v N r : ℝ}

open Returns
variable {δ κ : ℝ} {u f g : ℕ → ℝ}

lemma subpower_log (C r : ℝ) :
    Subpower fun n : ℕ => ‖C * Real.log (n:ℝ)^r‖ := by
  have h : Subpower fun n : ℕ => ‖Real.log (n:ℝ)^r‖ := by
    intro d hd
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop r hd).bound zero_lt_one)] with n z
    simpa only [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) d)] using z
  simp only [norm_mul]
  exact (Subpower.const ‖C‖).mul h (fun _ => norm_nonneg _)

lemma vanish (p : 0 < δ) (h : Subpower fun n : ℕ => ‖u n‖)
    (bound : ∀ᶠ n in atTop, ‖f n‖ ≤ (n:ℝ)^(-δ) * ‖g n‖) :
    (fun n : ℕ => u n * f n) =o[atTop] g := by
  apply isLittleO_iff.mpr
  intro ε ep
  filter_upwards [bound,(h.absorb p).eventually (gt_mem_nhds ep)] with n t a
  simp only [max_eq_right (norm_nonneg _)] at a
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right a.le (norm_nonneg _))

theorem uniform_power (p : 0 < δ) {a b : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, a n + δ ≤ b n) (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^(a n)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^(b n)) := by
  apply vanish (u:=fun n : ℕ => C * Real.log (n:ℝ)^r) (f:=fun n : ℕ => (n:ℝ)^(a n)) p
    (subpower_log C r)
  filter_upwards [h,eventually_ge_atTop 1] with n a₁ hn
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le l
  rw [Real.norm_of_nonneg (Real.rpow_nonneg np.le _),Real.norm_of_nonneg (Real.rpow_nonneg np.le _),
     ←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le l (by linarith)

end
end CoulombR12.LaunchDetails
