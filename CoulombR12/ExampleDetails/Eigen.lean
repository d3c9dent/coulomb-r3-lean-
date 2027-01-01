import CoulombR12.ExampleDetails.Action

/-! Equality in the negative radial bound forces a pointwise eigenvector. Use the double root of the nonnegative scalar quadratic. -/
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

lemma double_root {p q : ℝ} (h : ∀ s : ℝ, 0 ≤ 2*p*s + q*s^2) : p = 0 := by
  let f (s : ℝ) := 2*p*s + q*s^2
  have k : IsLocalMin f 0 := Eventually.of_forall (fun s => by
    show f 0 ≤ f s
    simpa only [f,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using h s)
  have d : HasDerivAt f (2*p) 0 := by
    refine (((hasDerivAt_id' (0:ℝ)).const_mul (2*p)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul q)).congr_deriv ?_
    norm_num
  linarith [k.hasDerivAt_eq_zero d]

lemma adverse_direction (A : R3 →L[ℝ] R3)
    (sym : ∀ x w, ⟪A x,w⟫ = ⟪x,A w⟫)
    (lb : ∀ w : R3, -c * ‖w‖^2 ≤ ⟪w,A w⟫)
    (eq : ⟪v,A v⟫ = -c * ‖v‖^2) : A v = -c • v := by
  have e (w : R3) : ⟪A v,w⟫ + c*⟪v,w⟫ = 0 := by
    apply double_root (q:=⟪w,A w⟫ + c*‖w‖^2)
    intro s
    have d := lb (v+s • w)
    rw [map_add,map_smul,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm (A v) w,←sym v w,eq] at d
    linarith
  apply sub_eq_zero.mp
  have l : ⟪A v - -c • v,A v - -c • v⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left]
    linarith [e (A v - -c • v)]
  exact inner_self_eq_zero.mp l

theorem eigen (P : Density T) (h : Invariant (P.f 0)) (a₀ : 0 ≤ a)
    (ab : a < b) (bs : b ≤ S) (st : S ≤ T) (q : Nonnegative P S) (z : PhasePoint)
    (k : blockB P a b z v = 0) (ht : t ∈ Icc a b) :
    P.J t (P.move a t z).1 (blockB P a t z v) = -kappa P t • (blockB P a t z v) := by
  have d := Icc_subset_Icc a₀ (bs.trans st) ht
  exact adverse_direction _ (P.sym t d _) (fun w =>
    (radial_form P d (Isometries.invariant P h d) w).ge.trans
      (Directional.at_pos P d w _)) (minimize P h a₀ ab bs st q z k ht)

end
end CoulombR12.ExampleDetails
