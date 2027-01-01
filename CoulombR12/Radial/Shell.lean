import CoulombR12.Radial.Profile

/-! The radial Jacobian and its trace identity away from the origin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Radial
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Exceptional (axis axis_norm basis_expansion)
open Directional (form)
open CoulombR3.Section4.InitialWindow (Sphere₂ surface surface_mass unit_norm)
attribute [local irreducible] Density.J
variable {I : Initial}
set_option synthInstance.maxSize 8192

lemma dnorm {u : ℝ → R3} (d : HasDerivAt u v t) (p : 0 < ‖u t‖) :
    HasDerivAt (fun s => ‖u s‖) (‖u t‖⁻¹ * ⟪u t,v⟫) t := by
  have h := (Real.hasDerivAt_sqrt (pow_pos p 2).ne').comp t d.norm_sq
  have e : (Real.sqrt ∘ fun s => ‖u s‖ ^ 2) = fun s => ‖u s‖ :=
    funext fun s => Real.sqrt_sq (norm_nonneg (u s))
  rw [e] at h
  refine h.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg (u t))]
  field_simp

lemma linearize {F : R3 → R3} {A : R3 →L[ℝ] R3} {k : ℝ → ℝ}
    (g : HasFDerivAt F A x) (p : ∀ y, F y = k ‖y‖ • y)
    (d : HasDerivAt k a ‖x‖) (xp : 0 < ‖x‖) (v : R3) :
    A v = k ‖x‖ • v + (a * ‖x‖⁻¹ * ⟪x,v⟫) • x := by
  let u (s : ℝ) := x+s • v
  have e : u 0 = x := by simp [u]
  have l : HasDerivAt u v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have m := dnorm l (by rwa [e])
  have j := (show HasFDerivAt F A (u 0) by rwa [e]).comp_hasDerivAt 0 l
  have b := (d.comp_of_eq 0 m (by rw [e])).smul l
  have y : F ∘ u = (k ∘ fun s => ‖u s‖) • u := funext fun s => p (u s)
  rw [y] at j
  have q := j.unique b
  simp only [comp_apply,e,← mul_assoc] at q
  exact q

lemma jacobian (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (xp : 0 < ‖x‖) :
    ∃ D : ℝ, ∀ v, P.J t x v = coeff P t ‖x‖ • v + (D * ⟪x,v⟫) • x :=
  ⟨_,linearize (P.de t ht x) (profile h) (diff P ht xp) xp⟩

lemma squares (x : R3) : ∑ i : Fin 3, ⟪x,axis i⟫ * ⟪axis i,x⟫ = ‖x‖^2 := by
  have e := congrArg (fun u : R3 => ⟪u,x⟫) (basis_expansion x)
  simp only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq] at e
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  exact congrArg (· * ⟪axis i,x⟫) ((real_inner_comm (axis i) x).trans
    (EuclideanSpace.basisFun_inner (Fin 3) ℝ x i))

/-- Radial and tangential eigenvalues. -/
lemma shell (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (xp : 0 < ‖x‖) :
    ∃ D : ℝ, 3 * coeff P t ‖x‖ + D * ‖x‖^2 = 4*Real.pi*rho (P.f t) x ∧
      ∀ v, P.J t x v = coeff P t ‖x‖ • v + (D * ⟪x,v⟫) • x := by
  obtain ⟨D,g⟩ := jacobian ht h xp
  refine ⟨D,?_,g⟩
  rw [← Gauss.poisson P ht x,Gauss.trace]
  simp only [form,g,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    axis_norm,one_pow,mul_one,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,squares]
  simp [Finset.sum_const]

end
end CoulombR12.Radial
