import CoulombR12.ClampedField.Change

/-! The two observation dates need not be on the same side of the pin. The inverse exists globally, is smooth and has absolute determinant at most two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

def offset (σ s t : ℝ) (w : Pair) : Pair :=
  (-P.change a₀ y h σ s (w.1 - w.2),P.change a₀ y h σ t (w.1 - w.2))

def effective (σ s t : ℝ) (w : Pair) : Pair :=
  (w.1 + ∫ r in σ..s, P.B a₀ y h σ r (w.1 - w.2),
   w.2 - ∫ r in σ..t, P.B a₀ y h σ r (w.1 - w.2))

lemma eff_eq (σ s t : ℝ) :
    P.effective a₀ y h σ s t = fun w => w - P.offset a₀ y h σ s t w := by
  funext w
  apply Prod.ext
  · change w.1 + P.change a₀ y h σ s (w.1-w.2) = w.1 - -P.change a₀ y h σ s (w.1-w.2)
    rw [sub_neg_eq_add]
  rfl

lemma relative (w z : Pair) :
    ‖(w.1-w.2)-(z.1-z.2)‖ ≤ 2 * ‖w-z‖ := by
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le (w-z)) (norm_snd_le (w-z)))

lemma offset_bound (hs : σ ∈ Icc 0 H) (l : a ≤ H) (r : b ≤ H) (w z : Pair) :
    ‖P.offset a₀ y h σ a b w-P.offset a₀ y h σ a b z‖ ≤ 4*P.small * ‖w-z‖ := by
  have p := P.small_pos
  have e (t : ℝ) (k : t ≤ H) :
      ‖P.change a₀ y h σ t (w.1-w.2) - P.change a₀ y h σ t (z.1-z.2)‖ ≤
        4*P.small * ‖w-z‖ := by
    refine (P.change_variation a₀ y h hs k _ _).trans ?_
    apply (mul_le_mul_of_nonneg_left (relative w z) (show 0 ≤ 2*P.small by positivity)).trans_eq
    ring
  rw [Prod.norm_def]
  refine max_le ?_ (e b r)
  simp only [offset,Prod.fst_sub,neg_sub_neg,norm_sub_rev (P.change _ _ _ _ _ (z.1-z.2))]
  exact e a l

theorem cycle_eff (hs : σ ∈ Icc 0 H) (l : a ≤ H) (r : b ≤ H)
    (j : 4*P.small ≤ tolerance) : ValidChange (P.effective a₀ y h σ a b) := by
  rw [P.eff_eq]
  apply valid
  · have d : ContDiff ℝ ∞ (fun w : Pair => w.1-w.2) := contDiff_fst.sub contDiff_snd
    exact ((P.change_smooth a₀ y h hs l).comp d).neg.prodMk
      ((P.change_smooth a₀ y h hs r).comp d)
  intro w z
  exact (P.offset_bound a₀ y h hs l r w z).trans (mul_le_mul_of_nonneg_right j (norm_nonneg _))

end Scale

end
end CoulombR12.ClampedField
