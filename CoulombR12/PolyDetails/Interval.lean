import CoulombR12.PolyDetails.Density

/-! The supremum identity, monotonicity and the N² bound on each interval, including a singleton. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

theorem scale_eq (sub : Icc a b ⊆ P.J) (ab : a ≤ b) :
    2 * scaleB P a b = intervalB P a b + (1+P.L₀) ∧
    1 + P.L₀ ≤ scaleB P a b ∧ scaleB P a b ≤ intervalB P a b := by
  have B := isCompact_Icc.bddAbove_image ((continuous P).mono sub)
  have n : 0 ≤ sSup (density P '' Icc a b) :=
    (nonnegative P a).trans (le_csSup B ⟨a,⟨le_rfl,ab⟩,rfl⟩)
  have u : intervalB P a b ≤ 1+P.L₀ + 2*sSup (density P '' Icc a b) := by
    refine intervalB_le P ab sub (fun t h => ?_)
    rw [ordered]
    exact mul_le_mul_of_nonneg_left (le_csSup B ⟨t,h,rfl⟩) (by norm_num)
  have l : sSup (density P '' Icc a b) ≤ (intervalB P a b-(1+P.L₀))/2 := by
    refine csSup_le ((nonempty_Icc.mpr ab).image _) ?_
    rintro _ ⟨t,h,rfl⟩
    have g := le_intervalB P sub h
    rw [ordered] at g
    linarith
  unfold scaleB
  exact ⟨by linarith,by linarith,by linarith⟩

theorem scale_mono (ab : a ≤ b) (sub : Icc a b ⊆ Icc c d) (j : Icc c d ⊆ P.J) :
    scaleB P a b ≤ scaleB P c d := by
  have cd := (sub (left_mem_Icc.mpr ab)).1.trans (sub (left_mem_Icc.mpr ab)).2
  linarith [(scale_eq (sub.trans j) ab).1,(scale_eq j cd).1,intervalB_mono P ab sub j]

theorem scale_bound (cn : 0 ≤ C)
    (inv : ∀ i j, X.sim i j → ∀ t ∈ X.J, (X.N*X.r i j t)⁻¹ ≤ C)
    (ab : a ≤ b) (sub : Icc a b ⊆ X.J) :
    scaleB X.toGroupSystem a b ≤ (1 + X.L₀ + (k:ℝ)^2*C^3)*X.N^2 :=
  (scale_eq sub ab).2.2.trans (intervalB_le_N_sq X cn inv ab sub)

end
end CoulombR12.PolyDetails
