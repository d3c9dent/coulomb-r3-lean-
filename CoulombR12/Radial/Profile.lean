import CoulombR12.Gauss.Trace
import CoulombR12.Isometries.Backward

/-! The radial field and its one-variable profile. -/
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

def speed (P : Density T) (t r : ℝ) := ⟪axis 0,selfField P.f t (r • axis 0)⟫
def coeff (P : Density T) (t r : ℝ) := speed P t r / r
def mass (P : Density T) (t r : ℝ) := r^2 * speed P t r
def source (P : Density T) (t r : ℝ) := rho (P.f t) (r • axis 0)

lemma parallel (h : Invariant (P.f t)) (x : R3) : ∃ c : ℝ, c • x = selfField P.f t x := by
  let V := Submodule.span ℝ ({x} : Set R3)
  have f : V.reflection x = x :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)
  exact Submodule.mem_span_singleton.mp ((Submodule.reflection_eq_self_iff (K:=V) _).mp
    ((Isometries.equivariant h V.reflection x).trans (by rw [f])))

lemma profile (h : Invariant (P.f t)) (x : R3) :
    selfField P.f t x = coeff P t ‖x‖ • x := by
  obtain ⟨c,g⟩ := parallel h x
  by_cases hx : x = 0
  · rw [← g,hx,smul_zero,smul_zero]
  let U := (Submodule.span ℝ ({x-‖x‖ • axis 0} : Set R3))ᗮ.reflection
  have e : U x = ‖x‖ • axis 0 :=
    Submodule.reflection_sub (by simp [norm_smul])
  have q := Isometries.equivariant h U x
  rw [← g,map_smul,e] at q
  rw [← g,coeff,speed,← q,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,axis_norm,one_pow,mul_one,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]

lemma ray (P : Density T) (ht : t ∈ Icc 0 T) (r : ℝ) :
    HasDerivAt (speed P t) (form (P.J t (r • axis 0)) (axis 0)) r := by
  have g := (P.de t ht (r • axis 0)).comp_hasDerivAt r
    ((hasDerivAt_id' r).smul_const (axis 0))
  simpa only [one_smul,inner_zero_left,add_zero] using!
    (hasDerivAt_const r (axis 0)).inner ℝ g

lemma diff (P : Density T) (ht : t ∈ Icc 0 T) (rp : 0 < r) :
    HasDerivAt (coeff P t)
      ((form (P.J t (r • axis 0)) (axis 0) * r - speed P t r)/r^2) r := by
  simpa only [mul_one] using! (ray P ht r).div (hasDerivAt_id' r) rp.ne'

lemma radial_source (h : Invariant (P.f t)) (x : R3) :
    rho (P.f t) x = source P t ‖x‖ :=
  Isometries.radial h (by simp [norm_smul])

end
end CoulombR12.Radial
