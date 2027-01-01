import CoulombR12.Convergence.Theorem
import CoulombR3.Section4.WarmTheorem

/-! Warm data and the C¹,¹ initial class. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Warm
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (RatesOn MomentLimit PathLimit window)
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {f₀ : PhasePoint → ℝ} {x : R3}

/-- Smooth input in the earlier ATG convention supplies the global C¹,¹ bound. -/
theorem regular (hs : HasCompactSupport f₀) (hc : ContDiff ℝ ∞ f₀) : C11.Regular f₀ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f₀) := hc.fderiv_right (by simp)
  obtain ⟨D,hD⟩ := compact_bound ((hs.fderiv ℝ).fderiv ℝ) (hd.continuous_fderiv (by decide))
  exact ⟨hc.differentiable (by simp),D,(norm_nonneg _).trans (hD 0),fun x y =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hd.differentiable (by decide) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ => hD z) convex_univ (mem_univ y) (mem_univ x)⟩

def ofInitial (I : Initial) : C11.Datum :=
  ⟨I.p,I.compact,regular I.compact I.smooth,I.nn,I.prob⟩

/-- At every occupied point the conditional density has a positive lower
bound on some velocity ball. Only continuity and nonnegativity are needed. -/
theorem open_ball (hc : Continuous f₀) (hn : ∀ z, 0 ≤ f₀ z) (h : 0 < rho f₀ x) :
    ∃ v : R3, ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ w ∈ ball v r, c < f₀ (x,w) / rho f₀ x := by
  have e : ∃ v : R3, 0 < f₀ (x,v) := by
    by_contra! d
    have u : (fun v : R3 => f₀ (x,v)) = fun _ => 0 :=
      funext fun v => le_antisymm (d v) (hn _)
    change 0 < ∫ v : R3, f₀ (x,v) at h
    rw [u,integral_zero] at h
    exact lt_irrefl _ h
  obtain ⟨v,hv⟩ := e
  have q := div_pos hv h
  have a : Continuous (fun w : R3 => f₀ (x,w) / rho f₀ x) :=
    (hc.comp (continuous_const.prodMk continuous_id)).div_const _
  obtain ⟨r,rp,k⟩ := Metric.eventually_nhds_iff.mp
    (a.continuousAt.eventually (lt_mem_nhds (half_lt_self q)))
  exact ⟨v,r,_,rp,half_pos q,fun _ w => k w⟩

end
end CoulombR12.Warm
