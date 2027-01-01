import CoulombR12.CubeDetails.Fibres

/-! Cauchy–Schwarz with the balancing parameter fixed before integrating all physical dates. Translation by a lattice vector permutes the columns. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CubeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (p R : ℝ) (w : Index) (M : Measure X) [IsFiniteMeasure M]

theorem square_fubini :
    (M.prod (pairs R)).real (sameShift F F p 0) =
      ∫ q, ∑' j, weight F p R j q ^ 2 ∂M := by
  simpa only [add_zero,sq] using (cross_fubini (μ:=M) F F p R 0).2

lemma fibre_square (q : X) (l : ℝ) :
    2*l * fibre (pairs R) (sameShift F G p w) q ≤
    l^2*fibre (pairs R) (sameShift F F p 0) q +
      fibre (pairs R) (sameShift G G p 0) q := by
  have a := shifted_sum F F p R 0 q
  have b := shifted_sum G G p R 0 q
  simp only [add_zero] at a b
  have b' := (Equiv.addRight w).hasSum_iff.mpr b
  refine hasSum_le (fun i => ?_) ((shifted_sum F G p R w q).mul_left (2*l))
    ((a.mul_left (l^2)).add b')
  change 2*l*(weight F p R i q * weight G p R (i+w) q) ≤
    l^2*(weight F p R i q * weight F p R i q) +
    weight G p R (i+w) q * weight G p R (i+w) q
  nlinarith only [sq_nonneg (l*weight F p R i q - weight G p R (i+w) q)]

lemma integrated (l : ℝ) :
    2*l * (M.prod (pairs R)).real (sameShift F G p w) ≤
    l^2 * (M.prod (pairs R)).real (sameShift F F p 0) +
      (M.prod (pairs R)).real (sameShift G G p 0) := by
  obtain ⟨i,e⟩ := fibre_fubini (μ:=M) (ν:=pairs R) (shift_m F G p w)
  obtain ⟨a,f⟩ := fibre_fubini (μ:=M) (ν:=pairs R) (shift_m F F p 0)
  obtain ⟨b,g⟩ := fibre_fubini (μ:=M) (ν:=pairs R) (shift_m G G p 0)
  rw [e,f,g,← integral_const_mul,← integral_const_mul (l^2),← integral_add (a.const_mul _) b]
  exact integral_mono (i.const_mul _) ((a.const_mul _).add b)
    (fun q => fibre_square F G p R w q l)

theorem cs {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (c : ∀ l : ℝ, 2*l*r ≤ l^2*s+t) :
    r ≤ Real.sqrt s * Real.sqrt t := by
  rw [←Real.sqrt_mul hs]
  have z : r^2 ≤ s*t := by
    rcases hs.eq_or_lt with h|h
    · by_contra! u
      have a : 0 < r := by rw [← h,zero_mul] at u; nlinarith
      have v := c ((t+1)/r)
      rw [← h,mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ a.ne'] at v
      linarith
    have v := c (r/s)
    field_simp at v
    nlinarith
  exact (Real.sqrt_sq hr).symm.le.trans (Real.sqrt_le_sqrt z)

theorem shift_cs :
    (M.prod (pairs R)).real (sameShift F G p w) ≤
      Real.sqrt ((M.prod (pairs R)).real (sameShift F F p 0)) *
        Real.sqrt ((M.prod (pairs R)).real (sameShift G G p 0)) :=
  cs measureReal_nonneg measureReal_nonneg measureReal_nonneg (integrated F G p R w M)

end
end CoulombR12.CubeDetails
