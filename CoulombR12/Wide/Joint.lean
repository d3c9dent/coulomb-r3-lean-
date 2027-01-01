import CoulombR12.Wide.Plane
import CoulombR12.Exceptional.Rank.Lines

/-! Joint first variation when both launch coordinates and the observation date vary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

open Exceptional.Rank (start kick drift drift_nn date_change shifted shifted_norm remainder)
variable {z' : PhasePoint} {w' : R3} {i k : Axis}

/-- The change of launch date and velocity may occur together. -/
theorem joint (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (hw : ‖w'‖ ≤ R) (d : |a-b| ≤ L) (v : ‖w'-w‖ ≤ L) :
    dist (P.move b a (start P z b w'))
      (start P z a w + ((a-b) • w,w'-w)) ≤ (drift P R+1)*L^2 := by
  have r := (norm_nonneg _).trans hw
  have x := date_change P ha hb z hw
  refine (dist_triangle _ _ _).trans ((add_le_add
    (x.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) d 2) (drift_nn P r)))
    (show dist (start P z a w' + ((a-b) • w',0))
      (start P z a w + ((a-b) • w,w'-w)) ≤ L^2 from ?_)).trans_eq (by ring))
  rw [dist_eq_norm,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,add_zero,start,kick]
  rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,
      show (P.move 0 a z).2+w'-((P.move 0 a z).2+w+(w'-w))=0 by abel,norm_zero]
  exact max_le ((mul_le_mul d v (norm_nonneg _) ((abs_nonneg _).trans d)).trans_eq
    (sq L).symm) (sq_nonneg _)

def cost (P : Density T) (R : ℝ) :=
  growth P * (drift P R+1) + Taylor P * R^2 + growth P * R + P.M

lemma cost_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) : 0 ≤ cost P R := by
  have := drift_nn P rn
  have := Taylor_nn P tn
  have := growth_pos P
  have := P.m_nonneg
  unfold cost
  positivity

theorem mix (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {h : PhasePoint} (rn : 0 ≤ R)
    (ln : 0 ≤ L) (hh : ‖h‖ ≤ R*L)
    (e : dist (P.move b a z') (z + h) ≤ (drift P R+1) * L^2) :
    ‖(P.move b t z').1 - (P.move a s z).1 -
      ((t-s) • (P.move a s z).2 + dPos P a s z h)‖ ≤
        cost P R * (|t-s|+L)^2 := by
  have tn := ha.1.trans ha.2
  have c := (growth_pos P).le
  have d := (move_bound P ha ht (P.move b a z') (z+h)).trans
    (mul_le_mul_of_nonneg_left e c)
  rw [P.move_comp hb ha ht,dist_eq_norm] at d
  have w := (dFlow_taylor P ha ht z h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (Taylor_nn P tn))
  have o := (norm_add_le _ _).trans (add_le_add d w)
  rw [←add_sub_assoc,←add_sub_assoc,sub_add_cancel] at o
  have k : ‖(P.move b t z').1 - (P.move a t z).1 - dPos P a t z h‖ ≤
      (growth P * (drift P R+1) + Taylor P * R^2)*L^2 :=
    ((norm_fst_le _).trans o).trans_eq (by ring)
  have g := pos_time_taylor P ha hs ht z
  have i : ‖dPos P a t z h - dPos P a s z h‖ ≤ growth P * |t-s| * (R*L) := by
    rw [←dist_eq_norm]
    exact (dPos_time P ha hs ht z h).trans
      (mul_le_mul_of_nonneg_left hh (mul_nonneg c (abs_nonneg _)))
  have A := (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add k i)) g)
  have u : L ≤ |t-s|+L := le_add_of_nonneg_left (abs_nonneg _)
  have v : |t-s| ≤ |t-s|+L := le_add_of_nonneg_right ln
  have := drift_nn P rn
  have := Taylor_nn P tn
  have b₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln u 2)
    (by positivity : 0 ≤ growth P * (drift P R+1) + Taylor P * R^2)
  have b₂ := mul_le_mul_of_nonneg_left (mul_le_mul u v (abs_nonneg _) (by positivity))
    (mul_nonneg c rn)
  have b₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) v 2) P.m_nonneg
  refine le_trans (le_of_eq ?_) (A.trans ?_)
  · congr 1
    abel
  unfold cost
  linarith only [b₁,b₂,b₃]

end
end CoulombR12.Wide
