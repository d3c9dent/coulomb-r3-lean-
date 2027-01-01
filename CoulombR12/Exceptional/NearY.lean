import CoulombR12.Exceptional.Witness

/-! (exception:nearY) and (exception:Ydiff) at arbitrary common velocities. -/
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
def Short (P : Density T) (J : Set ℝ) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J, |t-s| ≤ Local.localTime P.M

def delay (P : Density T) := 6*recover P
lemma delay_pos (P : Density T) : 0 < delay P := mul_pos (by norm_num) (recover_pos P)

theorem sight_thin (ha : l.1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hp : 0 < p)
    (h : sight P K R d D p (l,u₁) Y v t) :
    Thin (velocityBlock P 0 l.1 t l.2 v) (3*p^(0.43:ℝ)) := by
  rw [←blockB_eq P ha ht]
  have e := h.2.2.2.2.thin h.2.2.2.1 (by positivity)
  rw [mul_div_assoc,← Real.rpow_sub hp] at e
  norm_num at e ⊢
  exact e

theorem delay_bound (ha : l.1 ∈ Icc 0 T) (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (hj : Short P J) (hp : 0 < p) (h : sight P K R d D p (l,u₁) Y v s)
    (h' : sight P K R d D p (l,u₂) Y' v t) :
    |t-s| ≤ delay P*p^(0.43:ℝ) :=
  (thin_diameter P 0 ha hs.1 ht.1 (hj _ hs.2 _ ht.2) l.2 v
    (sight_thin ha hs.1 hp h) (sight_thin ha ht.1 hp h')).trans_eq (by unfold delay;ring)


lemma piece_vel (h : Y ∈ pieces D) : ‖Y.1.2‖ ≤ D :=
  (norm_snd_le _).trans (mem_closedBall_zero_iff.mp h.1)

lemma sight_target (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D)
    (h : sight P K R d D p (l,u₁) Y v s) :
    dist (pos P (l,s) v) (P.move 0 s Y.1).1 ≤ (1+D)*p^(0.43:ℝ) := by
  have q := Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (0.43:ℝ) ≤ 1)
  rw [Real.rpow_one] at q
  rw [add_mul,one_mul]
  refine (dist_triangle _ (Y.2 s) _).trans (add_le_add (h.2.1.2.2.trans q)
    (h.2.2.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num)) dn)))

def together (P : Density T) (R D : ℝ) :=
  2*(1+D) + ((R+P.M*T) + (D+P.M*T))*delay P

theorem near_Y (ha : l.1 ∈ Icc 0 T) (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (hj : Short P J) (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D)
    (y' : Y' ∈ pieces D) (h : sight P K R d D p (l,u₁) Y v s)
    (h' : sight P K R d D p (l,u₂) Y' v t) :
    dist (P.move 0 s Y.1).1 (P.move 0 s Y'.1).1 ≤ together P R D*p^(0.43:ℝ) := by
  have b := delay_bound ha hs ht hj hp h h'
  have n := ha.1.trans ha.2
  have m := mul_nonneg P.m_nonneg n
  have i := (P.pos_dist (z:=(l.2,v)) ha hs.1 ht.1 h.1).trans
    (mul_le_mul_of_nonneg_left b (add_nonneg ((norm_nonneg _).trans h.1) m))
  have j := (P.pos_dist (z:=Y'.1) (left_mem_Icc.mpr n) hs.1 ht.1 (piece_vel y')).trans
    (mul_le_mul_of_nonneg_left b (add_nonneg dn m))
  have a := sight_target hp hu dn h
  have c := sight_target hp hu dn h'
  rw [dist_comm] at a i
  refine (dist_triangle _ (pos P (l,s) v) _).trans (le_trans
    (add_le_add a ((dist_triangle _ (pos P (l,t) v) _).trans (add_le_add i
      ((dist_triangle _ (P.move 0 t Y'.1).1 _).trans (add_le_add c j))))) ?_)
  unfold together
  exact le_of_eq (by ring)


def matchCost (P : Density T) (R D : ℝ) := recover P * (2*together P R D)

theorem near_phase (hj : Short P J) (hp : 0 < p)
    (hs : s ∈ Icc 0 T ∩ J) (ht : t ∈ Icc 0 T ∩ J)
    (a : dist (P.move 0 s Y.1).1 (P.move 0 s Y'.1).1 ≤ together P R D*p^(0.43:ℝ))
    (b : dist (P.move 0 t Y.1).1 (P.move 0 t Y'.1).1 ≤ together P R D*p^(0.43:ℝ))
    (sep : p^(0.04:ℝ) ≤ |t-s|) (hu : u ∈ Icc 0 T) :
    dist (P.move 0 u Y.1) (P.move 0 u Y'.1) ≤ matchCost P R D*p^(0.39:ℝ) := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (0.04:ℝ))
  refine ((mul_le_mul_of_nonneg_right sep dist_nonneg).trans
    ((recover_flights P hu hs.1 ht.1 (hj _ hs.2 _ ht.2) Y.1 Y'.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add a b) (recover_pos P).le))).trans_eq ?_
  rw [mul_left_comm (p^(0.04:ℝ)),←Real.rpow_add hp,show (0.04:ℝ)+0.39=0.43 by norm_num]
  unfold matchCost
  ring

end Exceptional
end
end CoulombR12
