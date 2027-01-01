import CoulombR12.Exceptional.Rank.Relative
import CoulombR12.Exceptional.Rank.Large

/-! Linearization when the second launch is first moved to the date of
the first. This treats a velocity coordinate and the launch date alike. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

def dataCost (P : Density T) (R : ℝ) := growth P * drift P R + Taylor P * R^2
def mixCost (P : Density T) (R : ℝ) := dataCost P R + growth P * R + P.M

lemma data_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) : 0 ≤ dataCost P R :=
  add_nonneg (mul_nonneg (growth_pos P).le (drift_nn P rn))
    (mul_nonneg (Taylor_nn P tn) (sq_nonneg _))

lemma mix_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) : 0 ≤ mixCost P R :=
  add_nonneg (add_nonneg (data_nn P tn rn) (mul_nonneg (growth_pos P).le rn)) P.m_nonneg

theorem transport_taylor (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) {h : PhasePoint} (hh : ‖h‖ ≤ R)
    (e : dist (P.move b a z') (z + r • h) ≤ drift P R * |r|^2) :
    ‖(P.move b t z').1 - (P.move a t z).1 - r • dPos P a t z h‖ ≤ dataCost P R * |r|^2 := by
  have c := (growth_pos P).le
  have g := (move_bound P ha ht (P.move b a z') (z+r • h)).trans
    (mul_le_mul_of_nonneg_left e c)
  rw [P.move_comp hb ha ht,dist_eq_norm] at g
  have q := dFlow_taylor P ha ht z (r • h)
  rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow] at q
  have w := q.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _)) (Taylor_nn P (ha.1.trans ha.2)))
  have v := (norm_add_le _ _).trans (add_le_add g w)
  rw [←add_sub_assoc,←add_sub_assoc,sub_add_cancel] at v
  exact ((norm_fst_le _).trans v).trans_eq (by unfold dataCost; ring)

theorem space_time_taylor (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {h : PhasePoint} (hh : ‖h‖ ≤ R)
    (e : dist (P.move b a z') (z + r • h) ≤ drift P R * |r|^2) :
    ‖(P.move b t z').1 - (P.move a s z).1 -
      ((t-s) • (P.move a s z).2 + r • dPos P a s z h)‖ ≤
        mixCost P R * (|t-s|+|r|)^2 := by
  have rn := (norm_nonneg _).trans hh
  have k := transport_taylor P ha hb ht hh e
  have g := pos_time_taylor P ha hs ht z
  have i : ‖r • dPos P a t z h - r • dPos P a s z h‖ ≤
      |r| * (growth P * |t-s| * R) := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,←dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((dPos_time P ha hs ht z h).trans
      (mul_le_mul_of_nonneg_left hh (mul_nonneg (growth_pos P).le (abs_nonneg _)))) (abs_nonneg _)
  have a := (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add k i)) g)
  have u : |r| ≤ |t-s|+|r| := le_add_of_nonneg_left (abs_nonneg _)
  have v : |t-s| ≤ |t-s|+|r| := le_add_of_nonneg_right (abs_nonneg _)
  have b₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) u 2)
    (data_nn P (ha.1.trans ha.2) rn)
  have b₂ := mul_le_mul_of_nonneg_left (mul_le_mul u v (abs_nonneg _) (by positivity))
    (mul_nonneg (growth_pos P).le rn)
  have b₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) v 2) P.m_nonneg
  refine le_trans (le_of_eq ?_) (a.trans ?_)
  · congr 1
    abel
  unfold mixCost
  linarith only [b₁,b₂,b₃]

end Rank
end Exceptional
end
end CoulombR12
