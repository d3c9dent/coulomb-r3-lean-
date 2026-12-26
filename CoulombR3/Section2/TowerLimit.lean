import CoulombR3.Section2.TowerBasic
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
namespace Tower
variable {C D M : ℝ} {n : ℕ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {f : X → Y}

theorem J.closed {u : ℕ → X → Y} (h : ∀ i, J n D C (u i))
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x))) : J n D C f := by
  induction n generalizing Y C with
  | zero =>
    exact base.mpr fun x y => le_of_tendsto ((ht x).sub (ht y)).norm
      (Eventually.of_forall fun i => (h i).lip x y)
  | succ n ih =>
    have a := Jet.limitD (le_max_left 1 (max C (C*D)))
      (D := fun i => fderiv ℝ (u i))
      (Eventually.of_forall fun i x => ((succ.mp (h i)).1 x).hasFDerivAt)
      (Eventually.of_forall fun i x => ((succ.mp (h i)).2.1 x).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      (Eventually.of_forall fun i x y => ((succ.mp (h i)).2.2.lip x y).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))) ht
    exact succ.mpr ⟨fun x => (a x).1,fun x => le_of_tendsto (a x).2.norm
      (Eventually.of_forall fun i => (succ.mp (h i)).2.1 x),
      ih (fun i => (succ.mp (h i)).2.2) (fun x => (a x).2)⟩

theorem J.regular (h : J n D C f) : ContDiff ℝ n f := by
  induction n generalizing Y C with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact (h.lip x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨(succ.mp h).1,by simp,ih (succ.mp h).2.2⟩

theorem of_smooth (h : Jet.Smooth f) (k : ℕ) : ∃ c : ℝ, J k 1 c f := by
  induction k generalizing Y with
  | zero =>
    obtain ⟨c,hc⟩ := h.lip
    exact ⟨c,base.mpr hc⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := h.next.bd
    obtain ⟨c,hc⟩ := ih h.next
    refine ⟨max b c,mk h.diff (fun x => (hb x).trans (le_max_left _ _)) ?_⟩
    rw [mul_one]
    exact hc.mono (le_max_right _ _) zero_le_one

theorem initial_bounds (I : Initial) (k : ℕ) : ∃ c : ℝ, J k 1 c I.p :=
  of_smooth ⟨I.compact,I.smooth⟩ k

theorem smooth_limit {u : ℕ → X → Y}
    (h : ∀ k : ℕ, ∃ d c : ℝ, ∀ i, J k d c (u i))
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x))) : ContDiff ℝ ∞ f := by
  apply contDiff_infty.mpr
  intro k
  obtain ⟨d,c,hk⟩ := h k
  exact (J.closed hk ht).regular
end Tower
end
end CoulombR3.Section2.Background.Picard
