import CoulombR3.Section2.TowerFlow
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Jet (cap convolution_bound convolution_lip)
variable {R L T : ℝ}
theorem field_bound [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (n : ℕ) (A : R3 →L[ℝ] X →L[ℝ] Y) (R : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {C D T : ℝ} {g : ℝ → PhasePoint → X},
      CompactJet R C T g → 1 ≤ D → (∀ t ∈ Icc 0 T, J n D C (g t)) →
      ∀ t ∈ Icc 0 T, J n D (H*C) (convK A g t) := by
  induction n generalizing X Y with
  | zero =>
    refine ⟨max 1 (2*cap A 1 R),le_max_left ..,?_⟩
    intro C D T g h hd j t ht
    apply J.mono (base.mpr (convolution_lip h A ht (j t ht).lip)) _ (zero_le_one.trans hd)
    exact (show 2*cap A C R = 2*cap A 1 R*C by unfold cap; ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) h.pos)
  | succ n ih =>
    obtain ⟨H,hH,hb⟩ := ih (liftK A)
    refine ⟨max H (cap (liftK A) 1 R),hH.trans (le_max_left ..),?_⟩
    intro C D T g h hd j t ht
    have df := fun r hr x => ((succ.mp (j r hr)).1 x).hasFDerivAt
    have b := h.next df (joint j h.cont) (fun r hr => (succ.mp (j r hr)).2.1)
    apply mk (h.deriv A df b ht)
    · intro x
      exact (convolution_bound b _ ht x).trans ((show cap (liftK A) C R =
          cap (liftK A) 1 R*C by unfold cap; ring).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) h.pos))
    rw [mul_assoc]
    exact (hb (Scaled.raiseC b (le_mul_of_one_le_right h.pos hd)) hd
      (fun r hr => (succ.mp (j r hr)).2.2) t ht).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg h.pos (zero_le_one.trans hd)))
      (zero_le_one.trans hd)
end
end CoulombR3.Section2.Background.Picard.Tower
