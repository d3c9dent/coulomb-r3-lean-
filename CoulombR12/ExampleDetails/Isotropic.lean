import CoulombR12.Radial.Exterior
import CoulombR12.Directional.Joint

/-! The infimum of the field quadratic form is isotropic at each fixed time for a rotation invariant solution. -/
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

open Isometries (Invariant)
open Directional (m form)
open Exceptional (axis axis_norm)

theorem equivariance (P : Density T) (ht : t ∈ Icc 0 T)
    (h : Invariant (P.f t)) (U : R3 ≃ₗᵢ[ℝ] R3) (x v : R3) :
    U (P.J t x v) = P.J t (U x) (U v) := by
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  have e : A ∘ selfField P.f t = selfField P.f t ∘ A := funext (Isometries.equivariant h U)
  have b := A.hasFDerivAt.comp x (P.de t ht x)
  rw [e] at b
  have k := b.unique ((P.de t ht (A x)).comp x A.hasFDerivAt)
  exact congrArg (fun L : R3 →L[ℝ] R3 => L v) k

lemma isotropic (P : Density T) (ht : t ∈ Icc 0 T)
    (h : Invariant (P.f t)) (e : ‖v‖ = ‖w‖) :
    m P t v = m P t w := by
  let U := (Submodule.span ℝ ({v-w} : Set R3))ᗮ.reflection
  have k : U v = w := Submodule.reflection_sub e
  have j (x : R3) : form (P.J t x) v = form (P.J t (U x)) w := by
    rw [form,form,←k,←equivariance P ht h,U.inner_map_map]
  unfold m
  simp_rw [j]
  exact U.surjective.iInf_comp (fun x => form (P.J t x) w)

def kappa (P : Density T) (s : ℝ) := -m P s (axis 0)

lemma kappa_cont (P : Density T) : ContinuousOn (kappa P) (Icc 0 T) :=
  (Directional.time P (axis 0)).neg

lemma kappa_pos (P : Density T) (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) :
    0 < kappa P t := by
  have b : Radial.Inside (P.f t) P.c₀ := fun z hz => (norm_fst_le z).trans (P.jet.supp t ht z hz)
  have rp : 0 < P.c₀+1 := by linarith [P.hc₀]
  have u := Radial.negative ht h b rp (by linarith) (axis 0)
  rw [axis_norm,one_pow,mul_one] at u
  exact neg_pos.mpr (u.trans_lt (div_neg_of_neg_of_pos (by norm_num) (by positivity)))

lemma radial_form (P : Density T) (ht : t ∈ Icc 0 T) (h : Invariant (P.f t)) (v : R3) :
    m P t v = - kappa P t * ‖v‖^2 := by
  rw [isotropic (w:=‖v‖ • axis 0) P ht h (by simp [norm_smul]),
    Directional.homogeneity P ht,kappa,neg_neg,mul_comm]

end
end CoulombR12.ExampleDetails
