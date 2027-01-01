import CoulombR12.PolyDetails.Interval

/-! Recover the small-separation pair from the exact splitting test with the manuscript threshold. -/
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

/-- A split at a level where the background term is small must have a close
pair. This uses the unordered quantity and the actual threshold C. -/
theorem near (sub : Icc a b ⊆ P.J) (ab : a ≤ b) (cp : 1 ≤ C)
    (base : (b-a)^2 * (1+P.L₀) ≤ C/2) (bad : C < (b-a)^2*scaleB P a b)
    (hk : 0 < k) :
    ∃ i j : Fin k, ∃ t ∈ Icc a b, i < j ∧ P.sim i j ∧
      P.r i j t < (2*(k:ℝ)^2 * (b-a)^2/P.N)^(1/3:ℝ) := by
  have hsq : 0 < (b-a)^2 := sq_pos_of_ne_zero (by
    intro h
    rw [h] at bad
    norm_num at bad
    linarith)
  have h : 1/2 < (b-a)^2 * sSup (pairDensity P '' Icc a b) := by
    have e := congrArg ((b-a)^2 * ·) (scale_eq sub ab).1
    unfold intervalB at e
    linarith
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  let c := 1 / (2*(k:ℝ)^2*(b-a)^2)
  have pos : 0 < c := by unfold c; positivity
  have nn := P.hN
  have ex : ∃ (i j : Fin k) (t : ℝ), P.sim i j ∧ t ∈ Icc a b ∧
      c < (P.N*P.r i j t^3)⁻¹ := by
    by_contra q
    push Not at q
    have e : sSup (pairDensity P '' Icc a b) ≤ (k:ℝ)^2*c := by
      refine csSup_le ((nonempty_Icc.mpr ab).image _) ?_
      rintro _ ⟨t,ht,rfl⟩
      exact pairDensity_le_of_each_le P pos.le (fun i j s => q i j t s ht)
    refine (not_lt_of_ge ((mul_le_mul_of_nonneg_left e hsq.le).trans ?_)) h
    have nz : b-a ≠ 0 := fun e => by simp [e] at hsq
    exact le_of_eq (by unfold c; field_simp)
  obtain ⟨i,j,t,g,ht,r⟩ := ex
  have p := P.hsep i j g.1 g.2 t (sub ht)
  change 0 < P.r i j t at p
  have y : P.N*P.r i j t^3 < c⁻¹ := (lt_inv_comm₀ pos (by positivity)).mp r
  have z : P.r i j t < (2*(k:ℝ)^2 * (b-a)^2/P.N)^(1/3:ℝ) := by
    by_contra! f
    have q := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) f 3
    rw [rpow_third_cube (by positivity)] at q
    have e := (div_le_iff₀ nn).mp q
    simp only [c,one_div,inv_inv] at y
    linarith
  rcases lt_or_gt_of_ne g.2 with h | h
  · exact ⟨i,j,t,ht,h,g,z⟩
  · exact ⟨j,i,t,ht,h,⟨g.1.symm,g.2.symm⟩,by
      unfold GroupSystem.r
      rw [norm_sub_rev]
      exact z⟩

end
end CoulombR12.PolyDetails
