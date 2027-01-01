import CoulombR12.Rectangular.Domain

/-! Small second singular value gives a short window for two hits of the same flight. -/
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

theorem smallHit_thin (ha : l.1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hp : 0 < p)
    (h : smallHit P K R d D p (l,u₁) Y v t) :
    Thin (velocityBlock P 0 l.1 t l.2 v) (3*p^(0.43:ℝ)) := by
  rw [←blockB_eq P ha ht]
  obtain ⟨f,k⟩ := thin (B:=blockB P l.1 t (l.2,v))
    (y:=blockA P l.1 t (l.2,v) (u₁-v) - blockB P l.1 t (l.2,v) (field P l))
    (j:=jump P l v Y.1 t) h.2.2.2.2
  refine ⟨f,fun w a => (k w a).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem hit_delay (ha : l.1 ∈ Icc 0 T) (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (hj : Short P J) (hp : 0 < p) (h : smallHit P K R d D p (l,u₁) Y v s)
    (h' : smallHit P K R d D p (l,u₂) Y' v t) :
    |t-s| ≤ delay P*p^(0.43:ℝ) :=
  (thin_diameter P 0 ha hs.1 ht.1 (hj _ hs.2 _ ht.2) l.2 v
    (smallHit_thin ha hs.1 hp h) (smallHit_thin ha ht.1 hp h')).trans_eq (by unfold delay;ring)


lemma smallHit_target (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D)
    (h : smallHit P K R d D p (l,u₁) Y v s) :
    dist (pos P (l,s) v) (P.move 0 s Y.1).1 ≤ (1+D)*p^(0.43:ℝ) := by
  have q := Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (0.43:ℝ) ≤ 1)
  rw [Real.rpow_one] at q
  rw [add_mul,one_mul]
  refine (dist_triangle _ (Y.2 s) _).trans (add_le_add (h.2.1.2.2.trans q)
    (h.2.2.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num)) dn)))

theorem targets (ha : l.1 ∈ Icc 0 T) (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (hj : Short P J) (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D)
    (y' : Y' ∈ pieces D) (h : smallHit P K R d D p (l,u₁) Y v s)
    (h' : smallHit P K R d D p (l,u₂) Y' v t) :
    dist (P.move 0 s Y.1).1 (P.move 0 s Y'.1).1 ≤ together P R D*p^(0.43:ℝ) := by
  have b := hit_delay ha hs ht hj hp h h'
  have n := ha.1.trans ha.2
  have m := mul_nonneg P.m_nonneg n
  have i := (P.pos_dist (z:=(l.2,v)) ha hs.1 ht.1 h.1).trans
    (mul_le_mul_of_nonneg_left b (add_nonneg ((norm_nonneg _).trans h.1) m))
  have j := (P.pos_dist (z:=Y'.1) (left_mem_Icc.mpr n) hs.1 ht.1 (piece_vel y')).trans
    (mul_le_mul_of_nonneg_left b (add_nonneg dn m))
  have a := smallHit_target hp hu dn h
  have c := smallHit_target hp hu dn h'
  rw [dist_comm] at a i
  refine (dist_triangle _ (pos P (l,s) v) _).trans (le_trans
    (add_le_add a ((dist_triangle _ (pos P (l,t) v) _).trans (add_le_add i
      ((dist_triangle _ (P.move 0 t Y'.1).1 _).trans (add_le_add c j))))) ?_)
  unfold together
  exact le_of_eq (by ring)

end
end CoulombR12.Rectangular
