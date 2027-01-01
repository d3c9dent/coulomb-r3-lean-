import CoulombR12.FanDetails.Combine

/-! Two one-edge probability bounds with their intermediate sums on a common logarithmic-length grid. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
set_option synthInstance.maxSize 8192

open scoped Initial
variable {B : IntervalBackground} {s b R : ℝ} {X : ℝ → PhasePoint}

theorem dyadic (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R) (h : Track s b R X)
    (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ (n : ℕ) (Q : Option (Fin n) → ℝ), n = ⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ + 1 ∧
     (∀ a, Q a ∈ Icc (Real.sqrt b) 1) ∧
     (∀ v ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < v ∧ v ≤ Q a) ∧
     (Initial.law B).real (low B s b R X Q) ≤ shortCost B R * (∑ a, b^3/Q a) ∧
     shortCost B R * (∑ a, b^3/Q a) ≤ 3 * shortCost B R * b^2 * Real.sqrt b ∧
     (Initial.law B).real (event B s b X) ≤ (Initial.law B).real (low B s b R X Q) +
       (∑ a, b^2 * amount B s b R X (Q a)) ∧
     (∑ a, b^2 * amount B s b R X (Q a)) ≤ b^2 * longCost B R * (∑ a, Q a^2) ∧
     (∑ a, Q a^2) ≤ 3 ∧
     (Initial.law B).real (event B s b X) ≤ 2 * unitCost B R * b^2 := by
  obtain ⟨n,Q,eq,hq,cov,x,y⟩ := fan_edge_dyadic_scales hb hb1
  obtain ⟨a,c⟩ := combine hs hR h hb Q hq
  refine ⟨n,Q,eq,hq,cov,small hs hR h hb hb1 Q hq cov,?_,a,c,y,ordinary hs hR h hb hb1⟩
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  have cn : 0 ≤ shortCost B R := by
    have := B.hCf
    unfold shortCost
    positivity
  exact (mul_le_mul_of_nonneg_left x cn).trans_eq (by ring)

end
end CoulombR12.FanDetails
