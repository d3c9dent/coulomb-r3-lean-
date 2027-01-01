import CoulombR12.Exceptional.NearY
import CoulombR12.Exceptional.Tube

/-! Transporting the low-minor comparisons to one common time. -/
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
variable {q₀ : Site} {J : Set ℝ}
variable {Y Y' : Piece} {u₁ u₂ : R3} {M : ℝ}


structure Limits (P : Density T) (R D L : ℝ) : Prop where
  flow : growth P ≤ L
  size : 2*R ≤ L
  jump : (R+P.M*T) + (D+P.M*T) ≤ L
  block : growth P * (2*R) ≤ L
  variation : (growth P * delay P) * (2*R) ≤ L
  matchV : 2*P.M*delay P + matchCost P R D ≤ L

lemma limits_exist (P : Density T) (R D : ℝ) : ∃ L, Limits P R D L := by
  refine ⟨max (max (max (growth P) (2*R)) ((R+P.M*T) + (D+P.M*T)))
    (max (max (growth P * (2*R)) ((growth P * delay P) * (2*R)))
    (2*P.M*delay P + matchCost P R D)),?_⟩
  constructor <;> simp [le_max_iff]

theorem jump_move (lim : Limits P R D L) (ha : l.1 ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hp : 0 < p) (hu : p ≤ 1)
    (e : |t-s| ≤ delay P*p^(0.43:ℝ))
    (g : dist (P.move 0 s Y.1) (P.move 0 s Y'.1) ≤ matchCost P R D*p^(0.39:ℝ)) (v : R3) :
    dist (jump P l v Y.1 s) (jump P l v Y'.1 t) ≤ L*p^(0.39:ℝ) := by
  have u := P.m_nonneg
  have a := e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (0.39:ℝ) ≤ 0.43)) (delay_pos _).le)
  have b := mul_le_mul_of_nonneg_left a u
  have k := (move_vel P ha hs ht (l.2,v)).trans b
  have c := (move_vel P (left_mem_Icc.mpr (ha.1.trans ha.2)) hs ht Y'.1).trans b
  rw [dist_comm] at k c
  have y := (dist_triangle _ (P.move 0 s Y'.1).2 _).trans
    (add_le_add ((le_max_right ..).trans g) c)
  unfold jump
  rw [dist_eq_norm,sub_sub_sub_comm]
  rw [dist_eq_norm] at k y
  refine (norm_sub_le ..).trans ((add_le_add k y).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right lim.matchV (by positivity))

lemma match_data (lim : Limits P R D L) (ha : l.1 ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (hj : Short P J) (hp : 0 < p) (hu : p ≤ 1)
    (y' : Y' ∈ pieces D) (a : ‖u₁‖ ≤ R) (b : ‖u₂‖ ≤ R)
    (h : sight P K R d D p (l,u₁) Y v s) (h' : sight P K R d D p (l,u₂) Y' v t)
    (g : dist (P.move 0 s Y.1) (P.move 0 s Y'.1) ≤ matchCost P R D*p^(0.39:ℝ)) :
    Comparison p L (u₁-v) (u₂-v) := by
  let z := (l.2,v)
  obtain ⟨Q,q⟩ := inverse_blocks P ha hs.1 z lim.flow
  have e := delay_bound ha hs ht hj hp h h'
  have w₁ := (norm_sub_le u₁ v).trans ((add_le_add a h.1).trans_eq (two_mul R).symm)
  have w₂ := (norm_sub_le u₂ v).trans ((add_le_add b h'.1).trans_eq (two_mul R).symm)
  have zero := left_mem_Icc.mpr (ha.1.trans ha.2)
  have w : ‖jump P l v Y'.1 t‖ ≤ L :=
    (norm_sub_le ..).trans ((add_le_add (P.speed (z:=z) ha ht.1 h'.1)
      (P.speed (z:=Y'.1) zero ht.1 (piece_vel y'))).trans lim.jump)
  have k := (blockA_bound P ha hs.1 z (u₂-v)).trans
    ((mul_le_mul_of_nonneg_left w₂ (growth_pos _).le).trans lim.block)
  refine ⟨w₁.trans lim.size,_,_,blockA P l.1 t z,blockB P l.1 t z,Q,
    jump P l v Y.1 s,jump P l v Y'.1 t,0,q,
    by rw [norm_zero]; exact q.nn,w,k,h.2.2.2.1,?_,?_,jump_move lim ha hs.1 ht.1 hp hu e g v,?_⟩
  · rw [map_zero,sub_zero]
    exact h.2.2.2.2
  · rw [map_zero,sub_zero]
    exact h'.2.2.2.2
  rw [dist_comm]
  have z₁ := e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (0.39:ℝ) ≤ 0.43)) (delay_pos _).le)
  refine (blockA_time P ha hs.1 ht.1 z (u₂-v)).trans ?_
  have := growth_pos P
  have := delay_pos P
  refine (mul_le_mul (mul_le_mul_of_nonneg_left z₁ (growth_pos _).le) w₂ (norm_nonneg _)
    (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right lim.variation (by positivity))

end Exceptional
end
end CoulombR12
