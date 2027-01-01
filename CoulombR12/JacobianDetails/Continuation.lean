import CoulombR3.Section3.CoordinatesInsert

/-! Nonvanishing and the two-sided logarithmic bound on every partial insertion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

/-- Exclude a first zero before applying the mean value theorem to
the absolute log ratio. The derivative is only needed on the regular set. -/
theorem log_ratio {y v : ℝ → ℝ} {δ : ℝ} (nd : 0 ≤ δ) (c : Continuous y) (p : 0 < y 0)
    (d : ∀ r ∈ Icc (0:ℝ) 1, 0 < y r →
      |v r| ≤ δ ∧ HasDerivAt (fun t => Real.log (y t)) (v r) r) :
    ∀ r ∈ Icc (0:ℝ) 1, 0 < y r ∧ |Real.log (y r / y 0)| ≤ δ*r := by
  have a : ∀ r ∈ Icc (0:ℝ) 1, 0 < y r := by
    have b := no_zero nd c p (fun r hr hy => ⟨v r,(abs_le.mp (d r hr hy).1).1,(d r hr hy).2⟩)
    exact fun r hr => (mul_pos (Real.exp_pos _) p).trans_le (b r hr)
  have h : ∀ r ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => Real.log (y t)) (v r) (Icc 0 1) r :=
    fun r hr => (d r hr (a r hr)).2.hasDerivWithinAt
  have q : ∀ r ∈ Icc (0:ℝ) 1, ‖v r‖ ≤ δ := fun r hr =>
    (Real.norm_eq_abs _).le.trans (d r hr (a r hr)).1
  intro r hr
  refine ⟨a r hr,?_⟩
  have g := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h q
    (left_mem_Icc.mpr zero_le_one) hr
  rw [Real.log_div (a r hr).ne' p.ne']
  simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hr.1] using g

end
end CoulombR12.JacobianDetails
