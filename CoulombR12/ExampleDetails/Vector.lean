import CoulombR12.Angular.Energy

/-! Conservation of angular momentum for a scalar Jacobi coefficient, and constancy of the unit direction away from zeros. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

open Angular (preserve)

lemma vector_constant {g : ℝ → R3} (l : a ≤ b) (c : ContinuousOn g (Icc a b))
    (d : ∀ t ∈ Ioo a b, HasDerivAt g 0 t) : g b = g a := by
  let w := g b - g a
  have e : ⟪g b,w⟫ = ⟪g a,w⟫ := by
    apply preserve l (c.inner (𝕜:=ℝ) (continuousOn_const (c:=w)))
    intro t ht
    simpa using (d t ht).inner ℝ (hasDerivAt_const t w)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪w,w⟫ = 0 from
    (inner_sub_left (g b) (g a) w).trans (sub_eq_zero.mpr e)))

/-- Scalar coefficients give zero angular momentum, tested against any fixed vector. -/
lemma transport {X V : ℝ → R3} {f : ℝ → ℝ}
    (l : a ≤ b) (z : X a = 0)
    (cx : ContinuousOn X (Icc a b)) (cv : ContinuousOn V (Icc a b))
    (dx : ∀ t ∈ Ioo a b, HasDerivAt X (V t) t)
    (dv : ∀ t ∈ Ioo a b, HasDerivAt V (f t • X t) t) (w : R3) :
    ⟪X b,w⟫ • V b = ⟪V b,w⟫ • X b := by
  let g (s : ℝ) := ⟪X s,w⟫ • V s - ⟪V s,w⟫ • X s
  have c : ContinuousOn g (Icc a b) :=
    ((cx.inner (𝕜:=ℝ) continuousOn_const).smul cv).sub
      ((cv.inner (𝕜:=ℝ) continuousOn_const).smul cx)
  have d (t) (ht : t ∈ Ioo a b) : HasDerivAt g 0 t := by
    have m := dx t ht
    have n := dv t ht
    have k := hasDerivAt_const t w
    refine ((((m.inner ℝ k).smul n).sub ((n.inner ℝ k).smul m))).congr_deriv ?_
    simp only [inner_zero_right,zero_add,real_inner_smul_left,smul_smul]
    module
  exact sub_eq_zero.mp ((vector_constant l c d).trans (by simp [g,z]))

lemma derivative_normal {X : ℝ → R3} (d : HasDerivAt X v t)
    (p : 0 < ‖X t‖) (g : ‖X t‖^2 • v = ⟪v,X t⟫ • X t) :
    HasDerivAt (fun s => ‖X s‖⁻¹ • X s) 0 t := by
  have a := (Radial.dnorm d p).inv p.ne'
  refine (a.smul d).congr_deriv ?_
  have e : v = (‖X t‖^2)⁻¹ • ⟪v,X t⟫ • X t := by
    rw [← g,inv_smul_smul₀ (pow_pos p _).ne']
  simp only [Pi.inv_apply,real_inner_comm v (X t)]
  conv_lhs =>
    lhs
    rhs
    rw [e]
  rw [smul_smul,smul_smul,← add_smul]
  convert zero_smul ℝ (X t) using 2
  field_simp
  ring

end
end CoulombR12.ExampleDetails
