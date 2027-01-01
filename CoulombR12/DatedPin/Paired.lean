import CoulombR12.DatedPin.Block

/-! The joint volume at a paired anchor is at most N^η Q² p⁴. -/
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

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move

theorem paired_volume (h : returnCondition W F.toDensity) (S₀ : Threshold W μ)
    (dp : 0 < D) (cl : 1 ≤ C) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 D →
      Buffered S₀ c n K → ∀ (J : Set PhasePoint) (p Q u : ℝ), enlarged J p ⊆ K →
      (n:ℝ)^(-B) ≤ p → 0 < Q → Q ≤ 1 → u ∈ Icc 0 T →
      ∀ S : Set Twin, (∀ x ∈ S, Block F J p Q C u x.1 x.2) →
      volume S ≤ ENNReal.ofReal ((n:ℝ)^η * Q^2 * p^4) := by
  let g := 1+2*growth F.toDensity
  have gp : 1 ≤ g := le_add_of_nonneg_right (by positivity [growth_pos F.toDensity])
  let A := max D (max C g)
  have ad : D ≤ A := le_max_left ..
  have ac : C ≤ A := (le_max_left ..).trans (le_max_right ..)
  have ag : g ≤ A := (le_max_right ..).trans (le_max_right ..)
  have ap := dp.trans_le ad
  have cp := zero_lt_one.trans_le cl
  filter_upwards [integrated_two_free h S₀ (Initial.ends F) (Initial.lag_pos F) ap
    (half_pos he) hB hc,absorb_constant (C^2*g^4) he,
    Subpower.const (slowCost F D C) η he,eventually_gt_atTop 0]
    with n j b y np K m k i J p Q u o l q q₁ hu S e
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have pp := (Real.rpow_pos_of_pos hn _).trans_le l
  rcases le_or_gt Q p with s|s
  · apply (block_slow cp q s (o.trans k) e).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have ql := le_mul_of_one_le_left q.le cl
  have w : widen F p ≤ A*(C*Q) := mul_le_mul ag (s.le.trans ql) pp.le ap.le
  have f : p ≤ widen F p := le_mul_of_one_le_left pp.le gp
  obtain ⟨fin,r⟩ := j K m (k.trans (closedBall_subset_closedBall ad)) i 0
    (widen F p) (widen F p) (C*Q) (by rw [Force.cost_zero]; positivity)
    (mul_pos cp q) ((mul_le_of_le_one_right cp.le q₁).trans ac) (pp.trans_le f)
    w (l.trans f) w
  rw [Force.cost_zero,zero_div,add_zero,Real.one_rpow,mul_one] at r
  refine (block_fast hu s o e).trans (MarkPins.outer fin (r.trans ?_))
  calc
    _ = C^2*g^4 * (n:ℝ)^(η/2) * Q^2 * p^4 := by unfold widen g; ring
    _ ≤ _ := by gcongr

end
end CoulombR12.DatedPin
