import CoulombR12.ExampleDetails.Line
import CoulombR12.ExampleDetails.Eigen
import CoulombR12.Variation.Block

/-! The Jacobi kernel has the scalar, strictly positive interior mode described in the radial example. -/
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

open Directional (Nonnegative)
open Exceptional (blockB)
open Isometries (Invariant)
open Shooting (speed)

theorem mode (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint)
    (vn : v ≠ 0) (k : blockB P a b z v = 0) :
    Mode (fun t => blockB P a t z v) (fun t => speed P a t z v)
      (fun t => -kappa P t) a b := by
  have l := Variation.jacobi_flight P a₀ ab (bs.trans st) z v
  refine ⟨ab,l.cf,l.cu,l.start,k,fun _ d => l.ft d,?_,?_⟩
  · intro t ht
    exact (l.ut ht).congr_deriv (eigen P h a₀ ab bs st q z k (Ioo_subset_Icc_self ht))
  intro t ht b₀
  have i := Variation.injective a₀ ht.1 (ht.2.le.trans bs) st q
    (show t-a < S by linarith [ht.2]) z
  exact vn (i (b₀.trans (map_zero _).symm))

/-- At equality the amplitude solves the scalar Dirichlet equation and
is positive between the two endpoints. The normalized direction is fixed. -/
theorem positive_mode (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint)
    (vn : v ≠ 0) (k : blockB P a b z v = 0) :
    ∃ (e : R3) (φ u : ℝ → ℝ), ‖e‖ = 1 ∧ ContinuousOn φ (Icc a b) ∧
      ContinuousOn u (Icc a b) ∧ φ a = 0 ∧ φ b = 0 ∧
      (∀ t ∈ Icc a b, blockB P a t z v = φ t • e) ∧
      ∀ t ∈ Ioo a b, 0 < φ t ∧ HasDerivAt φ (u t) t ∧
        HasDerivAt u (-kappa P t * φ t) t := by
  have l := mode P h a₀ ab bs st q z vn k
  obtain ⟨e,u,e₁,e₂⟩ := l.positive_line
  refine ⟨e,(fun t => ⟪blockB P a t z v,e⟫),(fun t => ⟪speed P a t z v,e⟫),
    u,l.x.inner continuousOn_const,l.v.inner continuousOn_const,?_,?_,?_,?_⟩
  · dsimp only
    rw [show blockB P a a z v = 0 from l.start,inner_zero_left]
  · dsimp only
    rw [k,inner_zero_left]
  · intro t ht
    have g : blockB P a t z v = ‖blockB P a t z v‖ • e := e₁ t ht
    dsimp only
    rw [g,real_inner_smul_left,real_inner_self_eq_norm_sq,u,one_pow,mul_one]
  intro t ht
  refine ⟨e₂ t ht,?_,?_⟩
  · refine ((l.dx t ht).inner ℝ (hasDerivAt_const t e)).congr_deriv ?_
    simp
  refine ((l.dv t ht).inner ℝ (hasDerivAt_const t e)).congr_deriv ?_
  simp [real_inner_smul_left]

end
end CoulombR12.ExampleDetails
