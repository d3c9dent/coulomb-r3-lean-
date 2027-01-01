import CoulombR12.DatedPin.Visit

/-! The common flight estimate after dividing by the return duration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

theorem count (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → Buffered S c n K →
      ∀ p Q : ℝ, (n:ℝ)^(-B) ≤ p → p ≤ Q →
      volume (visit P K R d p Q) ≠ ⊤ ∧
      volume.real (visit P K R d p Q) ≤ (n:ℝ)^η * Q*p^2 := by
  let f := min (d/(4*1)) 1
  have fp : 0 < f := by unfold f; positivity
  filter_upwards [one_extra h S hR (half_pos hd) (D:=0) le_rfl (half_pos he) hB hc,
    absorb_constant (8/f) he,eventually_gt_atTop 0] with n a b np K m l p Q g u
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have hp := (Real.rpow_pos_of_pos hn _).trans_le g
  have qp := hp.trans_le u
  have y := a K m l 0 (Offset.zero le_rfl) (Offset.zero le_rfl) (2*p) (g.trans (by linarith))
  rw [Force.cost_zero,zero_div,add_zero,Real.one_rpow,mul_one] at y
  rw [measureReal_def,volume_visit]
  refine ⟨measure_ne_top _ _,?_⟩
  change (seeds T R).real (visit P K R d p Q) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < f * p / Q by positivity)
  apply (length m.measurableSet hd hp u P R).trans
  apply y.trans
  calc
    _ = f * p / Q * (8/f * (n:ℝ)^(η/2) * Q * p^2) := by field_simp; ring
    _ ≤ _ := by gcongr

end
end CoulombR12.DatedPin
