import CoulombR12.MixedDetails.Limit
import CoulombR12.Marks.Incoming

/-! Strict light-edge budget and comparison of the logarithmic displacement with the characteristic radius at large effective number. -/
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

variable {ψ ε : ℝ}

theorem light_edges (p₀ : LocalTestParams) (h : Fine p₀ ψ) (C : ℝ) (xp : x < p₀.nu)
    (ep : 2*ε < p₀.nu) (zp : 0 < z) :
    ∀ᶠ n : ℝ in atTop,
      C * Real.log n * n^(-(ψ/2)/60+2*max x (2*ε)/3) < z*n^(-(p₀.nu/5000)) := by
  have g : -(ψ/2)/60+2*max x (2*ε)/3 < -(p₀.nu/5000) := by
    linarith [h.fine,p₀.hnu_pos,max_lt xp ep]
  exact dominated C g zp

lemma effective_identity (np : 0 < N) (qp : 0 < Q) :
    Real.sqrt (effective N Q) * Passages.radius N Q = Q := by
  rw [radius_res np qp, mul_div_cancel₀ _ (show Real.sqrt (effective N Q) ≠ 0 by
    unfold effective; positivity)]

theorem primary (np : 0 < N) (qp : 0 < Q) (l : L ≤ Real.sqrt (effective N Q))
    (sm : x ≤ 1) :
    L/(N*Q^2) ≤ Passages.radius N Q ∧
    L/(N*Q^2)+Passages.radius N Q*Real.sqrt x ≤ 2*Passages.radius N Q := by
  have e : 0 < effective N Q := by unfold effective; positivity
  have rp : 0 < Passages.radius N Q := by unfold Passages.radius; positivity
  have g : L/(N*Q^2) ≤ Passages.radius N Q := by
    refine (div_le_div_of_nonneg_right l (by positivity : 0 ≤ N*Q^2)).trans_eq ?_
    rw [radius_res np qp,div_eq_div_iff (by positivity) (by positivity),
      ←pow_two,Real.sq_sqrt e.le,effective]
    ring
  have h := mul_le_of_le_one_right rp.le (Real.sqrt_le_one.mpr sm)
  exact ⟨g,by linarith⟩

theorem logarithm (hψ : 0 < ψ) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N^(3*ψ) ≤ effective N Q →
      C + Real.log N ≤ Real.sqrt (effective N Q) := by
  have x : 0 < 3*ψ/2 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_log_lt_power x
    (show (0:ℝ) < 2 by norm_num), (tendsto_rpow_atTop x).eventually_ge_atTop (2*C)]
    with n np l g Q h
  have e : Real.sqrt (n^(3*ψ)) = n^(3*ψ/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul np.le]
    congr 1
    ring
  exact le_trans (by rw [e]; linarith) (Real.sqrt_le_sqrt h)

end
end CoulombR12.MixedDetails
