import CoulombR12.Dependence.Stable

/-! A central ball and four separated balls with affinely independent centers. -/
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

def direction : Fin 4 → Fin 3 := ![0,1,2,0]
def distance (R : ℝ) (i : Fin 4) := 20*R*((i.val:ℝ)+1)
def center (R : ℝ) (i : Fin 4) := distance R i • axis (direction i)

lemma bounds (rp : 0 < R) (i : Fin 4) : 20*R ≤ distance R i ∧ distance R i ≤ 80*R := by
  have q := show 0 ≤ 20*R by positivity
  have l : (i.val:ℝ) + 1 ≤ 4 := by exact_mod_cast (show i.val+1 ≤ 4 from i.isLt)
  exact ⟨le_mul_of_one_le_right q (le_add_of_nonneg_left (by positivity)),
    (mul_le_mul_of_nonneg_left l q).trans_eq (by ring)⟩

lemma norm (rp : 0 < R) (i : Fin 4) : ‖center R i‖ = distance R i := by
  have p := (show 0 ≤ 20*R by positivity).trans (bounds rp i).1
  rw [center,norm_smul,Real.norm_of_nonneg p,axis_norm,mul_one]

lemma apart (rp : 0 < R) (e : i < j) : distance R i + 20*R ≤ distance R j := by
  have l : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from e)
  have q := mul_le_mul_of_nonneg_left l (show 0 ≤ 20*R by positivity)
  unfold distance
  linarith only [q]

def cluster (R : ℝ) : Set R3 :=
  closedBall 0 (4*R) ∪ ⋃ i : Fin 4, closedBall (center R i) R

lemma closed (R : ℝ) : IsClosed (cluster R) :=
  isClosed_closedBall.union (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

lemma cases (h : x ∈ cluster R) :
    ‖x‖ ≤ 4*R ∨ ∃ i, dist x (center R i) ≤ R :=
  h.imp mem_closedBall_zero_iff.mp (fun h => mem_iUnion.mp h)

lemma band (rp : 0 < R) (h : dist x (center R i) ≤ R) :
    distance R i - R ≤ ‖x‖ ∧ ‖x‖ ≤ distance R i + R := by
  have m := abs_le.mp ((abs_norm_sub_norm_le x (center R i)).trans (show ‖x-center R i‖ ≤ R by
    rwa [← dist_eq_norm]))
  rw [norm rp i] at m
  constructor <;> linarith

end
end CoulombR12.Markers
