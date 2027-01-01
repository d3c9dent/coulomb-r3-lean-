import CoulombR12.Markers.Centers

/-! The central component and the four smaller balls can be identified by distance alone. -/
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

lemma unique (rp : 0 < R) (h : x ∈ cluster R)
    (a : distance R i - 5*R ≤ ‖x‖) (b : ‖x‖ ≤ distance R i + 5*R) :
    x ∈ closedBall (center R i) R := by
  rcases cases h with k | ⟨j,q⟩
  · linarith [(bounds rp i).1]
  have e := band rp q
  rcases lt_trichotomy i j with g|rfl|g
  · linarith [apart rp g,e.1]
  · exact q
  linarith [apart rp g,e.2]

lemma central (rp : 0 < R) (h : U 0 ∈ cluster R) (k : U ((3*R) • axis 0) ∈ cluster R) :
    ‖U 0‖ ≤ 4*R := by
  rcases cases h with p | ⟨i,e⟩
  · exact p
  let y := U ((3*R) • axis 0)
  have d : dist y (U 0) = 3*R := by
    unfold y
    rw [U.dist_eq,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (by positivity),axis_norm,mul_one]
  have u := abs_le.mp ((abs_norm_sub_norm_le y (U 0)).trans_eq ((dist_eq_norm _ _).symm.trans d))
  have s := band rp e
  have g : dist y (center R i) ≤ R :=
    unique rp k (i:=i) (by linarith [s.1]) (by linarith [s.2])
  have a := dist_triangle y (center R i) (U 0)
  rw [d,dist_comm _ (U 0)] at a
  linarith

lemma marker (rp : 0 < R) (p : ‖U 0‖ ≤ 4*R) (h : x ∈ ball (center R i) R)
    (k : U x ∈ cluster R) : U x ∈ closedBall (center R i) R := by
  have e := band rp (mem_ball.mp h).le
  have a := abs_le.mp (abs_norm_sub_norm_le (U x) (U 0))
  rw [← dist_eq_norm,U.dist_eq,dist_zero_right] at a
  have d := norm_sub_le (U x) (U 0)
  rw [← dist_eq_norm,U.dist_eq,dist_zero_right] at d
  exact unique rp k (by linarith [e.1]) (by linarith [e.2])

end
end CoulombR12.Markers
