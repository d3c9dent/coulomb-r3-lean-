import CoulombR12.Repetition.Sum
import CoulombR3.Section3.DiagonalTheorem

/-! Fixed-support summation on the elapsed-time axis. Only the retained integral involves adjusted masses. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Propagation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}

theorem fixed (D : Finset (Sym2 V)) (R : ℕ)
    (E : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (A : (D → ℕ) → Prop)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (c : Cells (Sym2 V) J₀) {s T : ℝ} (hs : 0 ≤ s) (ht : s ≤ T)
    (finite : ∀ e ∈ D, extraMoment k c s e ≠ ⊤) :
    (∑' r : {r : D → ℕ // A r}, fixedRepWeightedSum D E k s r.val) ≤
    2 * (2 : ℝ≥0∞)^D.card *
      (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * (extraMoment k c s e).toReal))) *
      ((∏ e : D, ∫⁻ u in Icc 0 s, adjusted c k e.val u) *
        ENNReal.ofReal ((max 1 T)^R * walkLn R D.card T)) := by
  have b := Repetition.summation D ∅ 0 E A (by intros; exact Nat.zero_le _) k hk c s 1
    le_rfl ENNReal.one_ne_top finite (fun _ => True) (by simp) (by intros; trivial)
  simp only [Set.notMem_empty, ↓reduceIte, one_mul, pow_zero, mul_one, and_true] at b
  apply b.trans
  apply mul_le_mul' le_rfl
  let f := fun e : D => (Icc 0 s).indicator (adjusted c k e.val)
  have p : (∏ e : D, ∫⁻ u in Icc 0 s, adjusted c k e.val u) = ∫⁻ t : D → ℝ, ∏ e : D, f e (t e) := by
    rw [lintegral_pi_prod f (fun e => (adjusted_meas c hk _).indicator measurableSet_Icc)]
    exact Finset.prod_congr rfl fun e _ => (lintegral_indicator measurableSet_Icc _).symm
  rw [p,← lintegral_mul_const' _ _ (ENNReal.ofReal_ne_top : ENNReal.ofReal ((max 1 T)^R * walkLn R D.card T) ≠ ⊤)]
  have m : MeasurableSet {t : D → ℝ | ∀ e, t e ∈ Icc 0 s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun e => (measurable_pi_apply e) measurableSet_Icc
  refine le_trans (setLIntegral_mono' m ?_) (lintegral_mono' Measure.restrict_le_self le_rfl)
  intro t h
  have ht' : ∀ e, t e ∈ Icc 0 s := h
  simp only [f,indicator_of_mem (ht' _)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (elapsed_gaps D t R hs ht ht'))

end
end CoulombR12.Propagation
