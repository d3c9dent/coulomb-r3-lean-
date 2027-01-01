import CoulombR12.Markers.Identify

/-! Four fixed centers determine the isometry pointwise. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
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
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

lemma ball_center (rp : 0 < R) (h : ball x R ⊆ closedBall y R) : x = y := by
  have i := closure_minimal h isClosed_closedBall
  rw [closure_ball x rp.ne'] at i
  by_contra e
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  let a := R/‖x-y‖
  have g : 0 < a := div_pos rp p
  have j : a * ‖x-y‖ = R := div_mul_cancel₀ _ p.ne'
  have k : x + a • (x-y) ∈ closedBall x R := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg g.le,j]
  have q := i k
  have d : x + a • (x-y) - y = (1+a) • (x-y) := by rw [add_smul,one_smul];abel
  rw [mem_closedBall,dist_eq_norm,d,norm_smul,Real.norm_of_nonneg (by positivity),add_mul,one_mul,j] at q
  linarith

lemma fixed (rp : 0 < R) (h : U 0 ∈ cluster R) (k : U ((3*R) • axis 0) ∈ cluster R)
    (f : ∀ i, MapsTo U (ball (center R i) R) (cluster R)) (i : Fin 4) :
    U (center R i) = center R i := by
  apply ball_center rp
  rw [← U.image_ball]
  rintro _ ⟨x,hx,rfl⟩
  exact marker rp (central rp h k) hx (f i hx)

lemma determine (rp : 0 < R) (h : ∀ i, dist x (center R i) = dist y (center R i)) :
    x = y := by
  have eq (i : Fin 4) :
      ‖x‖^2 - ‖y‖^2 = 2 * distance R i * (x (direction i) - y (direction i)) := by
    have q := congrArg (fun d : ℝ => d^2) (h i)
    simp only [dist_eq_norm,norm_sub_sq_real,center,real_inner_smul_right] at q
    have e (z : R3) (k : Fin 3) : ⟪z,axis k⟫ = z k :=
      (real_inner_comm (axis k) z).trans (EuclideanSpace.basisFun_inner (Fin 3) ℝ z k)
    simp only [e] at q
    linarith only [q]
  have a := eq 0
  have b := eq 1
  have c := eq 2
  have d := eq 3
  rw [show direction 0 = 0 from rfl] at a
  rw [show direction 1 = 1 from rfl] at b
  rw [show direction 2 = 2 from rfl] at c
  rw [show direction 3 = 0 from rfl] at d
  norm_num [distance] at a b c d
  have a₀ : x 0 = y 0 := by apply mul_left_cancel₀ rp.ne'; linarith only [a,d]
  have a₁ : x 1 = y 1 := by apply mul_left_cancel₀ rp.ne'; linarith only [a,b,d]
  have a₂ : x 2 = y 2 := by apply mul_left_cancel₀ rp.ne'; linarith only [a,c,d]
  ext i
  fin_cases i
  · exact a₀
  · exact a₁
  · exact a₂

theorem rigid (rp : 0 < R) (h : U 0 ∈ cluster R) (k : U ((3*R) • axis 0) ∈ cluster R)
    (f : ∀ i, MapsTo U (ball (center R i) R) (cluster R)) :
    ∀ x, U x = x := by
  intro x
  apply determine rp
  intro i
  exact (congrArg (dist (U x)) (fixed rp h k f i).symm).trans (U.dist_eq x _)

end
end CoulombR12.Markers
