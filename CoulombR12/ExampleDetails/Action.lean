import CoulombR12.ExampleDetails.Isotropic
import CoulombR12.Variation.Equality
import CoulombR12.Variation.Jacobi

/-! A vector in the shooting kernel has zero Jacobi action and zero scalar comparison action, with equality at every point. -/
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
open Shooting (speed)
open Isometries (Invariant)

lemma minimize (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint)
    (k : blockB P a b z v = 0) (ht : t ∈ Icc a b) :
    ⟪blockB P a t z v,P.J t (P.move a t z).1 (blockB P a t z v)⟫ =
      -kappa P t * ‖blockB P a t z v‖^2 := by
  have u := Variation.jacobi_flight P a₀ ab (bs.trans st) z v
  have d := Icc_subset_Icc a₀ (bs.trans st) ht
  exact (u.attains bs st q k ht).symm.trans (radial_form P d (Isometries.invariant P h d) _)

theorem kernel (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint)
    (k : blockB P a b z v = 0) :
    (∫ t in a..b, ‖speed P a t z v‖^2 +
      ⟪blockB P a t z v,P.J t (P.move a t z).1 (blockB P a t z v)⟫) = 0 ∧
    (∫ t in a..b, ‖speed P a t z v‖^2 -
      kappa P t * ‖blockB P a t z v‖^2) = 0 := by
  have u := Variation.jacobi_flight P a₀ ab (bs.trans st) z v
  have l : (∫ t in a..b, ‖speed P a t z v‖^2 +
      ⟪blockB P a t z v,P.J t (P.move a t z).1 (blockB P a t z v)⟫) = 0 :=
    u.total.trans (by rw [k,inner_zero_left])
  refine ⟨l,(intervalIntegral.integral_congr ?_).trans l⟩
  intro t ht
  dsimp only
  rw [minimize (t:=t) P h a₀ ab bs st q z k (uIcc_of_le ab.le ▸ ht),neg_mul,sub_eq_add_neg]

end
end CoulombR12.ExampleDetails
