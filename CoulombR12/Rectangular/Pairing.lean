import CoulombR12.Rectangular.Simultaneous
import CoulombR12.Rectangular.Projection

/-! Pairing the two observations with the same actual field value at launch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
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

variable {D : ℝ} {l : Launch} {Z : ℝ → R3} {I J : Set ℝ} {S₀ : Set R3}
  {K : Set PhasePoint} {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site}

theorem at_hit (ha : l.1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (y : Y ∈ pieces D) (a : ‖u₁‖ ≤ R)
    (small : 4*cap P R D*p^(0.43:ℝ) ≤ p^(0.42:ℝ))
    (h : smallHit P K R d D p (l,u₁) Y v t) :
    let B := blockB P l.1 t (l.2,v)
    Flat B (blockA P l.1 t (l.2,v) (u₁-v) - B (field P l)) (jump P l v Y.1 t) (p^(0.42:ℝ)) := by
  have u := flat (B:=blockB P l.1 t (l.2,v))
    (y:=blockA P l.1 t (l.2,v) (u₁-v) - blockB P l.1 t (l.2,v) (field P l))
    (j:=jump P l v Y.1 t) h.2.2.2.2
    (bounded (e:=(l,u₁)) (P:=P) (v:=v) (z:=Y.1) ha ht a h.1 (piece_vel y))
  exact fun f hf => ⟨fun i => ((u f hf).1 i).trans small,(u f hf).2.trans small⟩

lemma match_points (lim : Limits P R D L) (ha : l.1 ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (hj : Short P J) (hp : 0 < p) (hu : p ≤ 1)
    (fieldBound : P.M ≤ L) (small : 4*cap P R D*p^(0.43:ℝ) ≤ p^(0.42:ℝ))
    (y : Y ∈ pieces D) (y' : Y' ∈ pieces D) (a : ‖u₁‖ ≤ R) (b : ‖u₂‖ ≤ R)
    (h : smallHit P K R d D p (l,u₁) Y v s) (h' : smallHit P K R d D p (l,u₂) Y' v t)
    (g : dist (P.move 0 s Y.1) (P.move 0 s Y'.1) ≤ matchCost P R D*p^(0.39:ℝ)) :
    PairComparison p L (u₁-v) (u₂-v) := by
  let z := (l.2,v)
  obtain ⟨Q,q⟩ := inverse_blocks P ha hs.1 z lim.flow
  have e := hit_delay ha hs ht hj hp h h'
  have w₁ := (norm_sub_le u₁ v).trans ((add_le_add a h.1).trans_eq (two_mul R).symm)
  have w₂ := (norm_sub_le u₂ v).trans ((add_le_add b h'.1).trans_eq (two_mul R).symm)
  have zero := left_mem_Icc.mpr (ha.1.trans ha.2)
  have w : ‖jump P l v Y'.1 t‖ ≤ L :=
    (norm_sub_le ..).trans ((add_le_add (P.speed (z:=z) ha ht.1 h'.1)
      (P.speed (z:=Y'.1) zero ht.1 (piece_vel y'))).trans lim.jump)
  have k := (blockA_bound P ha hs.1 z (u₂-v)).trans
    ((mul_le_mul_of_nonneg_left w₂ (growth_pos _).le).trans lim.block)
  refine ⟨w₁.trans lim.size,_,_,blockA P l.1 t z,blockB P l.1 t z,Q,
    jump P l v Y.1 s,jump P l v Y'.1 t,field P l,q,
    by rw [at_launch P ha];exact (P.be _ ha _).trans fieldBound,w,k,h.2.2.2.1,?_,?_,jump_move lim ha hs.1 ht.1 hp hu e g v,?_⟩
  · exact at_hit ha hs.1 y a small h
  · exact at_hit ha ht.1 y' b small h'
  rw [dist_comm]
  have z₁ := e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (0.39:ℝ) ≤ 0.43)) (delay_pos _).le)
  refine (blockA_time P ha hs.1 ht.1 z (u₂-v)).trans ?_
  have := growth_pos P
  have := delay_pos P
  refine (mul_le_mul (mul_le_mul_of_nonneg_left z₁ (growth_pos _).le) w₂ (norm_nonneg _)
    (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right lim.variation (by positivity))

end
end CoulombR12.Rectangular
