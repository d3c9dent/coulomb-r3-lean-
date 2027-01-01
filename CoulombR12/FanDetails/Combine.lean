import CoulombR12.FanDetails.Small
import CoulombR12.FanDetails.Markov

/-! Charge a hit by either its small-test part or the sum of Markov bounds at the exact same speed bins. -/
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

def amount (B : IntervalBackground) (s b R : ℝ) (X : ℝ → PhasePoint) (Q : ℝ) :=
  bill B (fun t => (X t).1) (fun t => (X t).2) s b Q (C₃ B R)

def longCost (B : IntervalBackground) (R : ℝ) := B.Cf * unitBallVolumeR3^2 * C₃ B R^6

theorem combine {ι : Type} [Fintype ι] (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R)
    (h : Track s b R X) (hb : 0 < b) (Q : ι → ℝ)
    (hq : ∀ a, Q a ∈ Icc (Real.sqrt b) 1) :
    (Initial.law B).real (event B s b X) ≤ (Initial.law B).real (low B s b R X Q) +
      ∑ a, b^2 * amount B s b R X (Q a) ∧
    (∑ a, b^2 * amount B s b R X (Q a)) ≤ b^2 * longCost B R * ∑ a, Q a^2 := by
  let E (a : ι) := {z | ENNReal.ofReal ((b^2)⁻¹) ≤ test B s b R X (Q a) z}
  have cp : 0 < C₃ B R := by unfold C₃; linarith [B.hC0,B.hEmax]
  have hM (a : ι) := markov B (fun t => (X t).1) (fun t => (X t).2) h.meas.fst h.meas.snd
    hs hb ((Real.sqrt_pos.mpr hb).trans_le (hq a).1) cp
  have cov : event B s b X ⊆ low B s b R X Q ∪ ⋃ a, E a := by
    intro z hz
    by_cases k : ∀ a, test B s b R X (Q a) z < ENNReal.ofReal ((b^2)⁻¹)
    · exact Or.inl ⟨hz,k⟩
    obtain ⟨i,hi⟩ := not_forall.mp k
    exact Or.inr (mem_iUnion.mpr ⟨i,le_of_not_gt hi⟩)
  constructor
  · exact (measureReal_mono cov).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ((measureReal_iUnion_fintype_le E).trans
        (Finset.sum_le_sum fun a _ => (hM a).1))))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM a).2 (sq_nonneg _)

end
end CoulombR12.FanDetails
