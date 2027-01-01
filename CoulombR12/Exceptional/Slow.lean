import CoulombR12.Exceptional.Gaps
import CoulombR12.Exceptional.Shared
import CoulombR12.Exceptional.Rank.Bound

/-! Removing small relative velocities by comparison with one and the
same unforced phase on each target piece. -/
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
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}
variable {F : Finset ℝ} {B : ListOf m} {q₁ : Site}

def slow (P : Density T) (D p : ℝ) (l : Launch) (Y : Piece) :=
  closedBall (P.move 0 l.1 Y.1).2 (growth P * (1+D) * p^(0.001:ℝ))

def slowCost (P : Density T) (D : ℝ) := (growth P * (1+D))^3 * unitBallVolumeR3

lemma slow_nn (P : Density T) (dn : 0 ≤ D) : 0 ≤ slowCost P D := by
  have := growth_pos P
  exact mul_nonneg (by positivity) unitBallVolumeR3_nonneg

lemma slow_at (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (ha : l.1 ∈ Icc 0 T) (ht : t ∈ Icc 0 T ∩ I) (hy : Approx P D p Y I)
    (i : dist (pos P (l,t) v) (Y.2 t) ≤ p)
    (s : ‖jump P l v Y.1 t‖ ≤ p^(0.001:ℝ)) :
    v ∈ slow P D p l Y := by
  have h₀ := left_mem_Icc.mpr (ha.1.trans ha.2)
  have e := move_bound P ht.1 ha (P.move l.1 t (l.2,v)) (P.move 0 t Y.1)
  rw [P.inverse_move ha ht.1,P.move_comp h₀ ht.1 ha] at e
  apply mem_closedBall.mpr
  refine (le_max_right ..).trans (e.trans ?_)
  rw [mul_assoc,Prod.dist_eq]
  apply mul_le_mul_of_nonneg_left _ (growth_pos _).le
  rw [add_mul,one_mul]
  apply max_le
  · have q := Rank.mono pp pu (by norm_num : (0.001:ℝ) ≤ 1)
    rw [Real.rpow_one] at q
    exact (dist_triangle _ (Y.2 t) _).trans
      (add_le_add (i.trans q) ((hy.near t ht.2).trans
        (mul_le_mul_of_nonneg_left (Rank.mono pp pu (by norm_num)) dn)))
  rw [dist_eq_norm]
  exact s.trans (le_add_of_nonneg_right (by positivity))

lemma slow_volume (P : Density T) (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (R : ℝ) (l : Launch) (Y : Piece) :
    (velocities R).real (slow P D p l Y) ≤ slowCost P D*p^(0.000025:ℝ) := by
  have := growth_pos P
  unfold velocities slow
  rw [measureReal_restrict_apply measurableSet_closedBall]
  refine (measureReal_mono inter_subset_left measure_closedBall_lt_top.ne).trans ?_
  rw [volume_real_closedBall_R3 _ (by positivity),mul_pow,←Real.rpow_mul_natCast pp.le,
    mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Rank.mono pp pu (by norm_num)) (slow_nn P dn)

def minorSet (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (F : Finset ℝ)
    (q : Site) (Y : Piece) :=
  slow P D p q.1 Y ∪ ⋃ s ∈ F, candidates P K R d D p (window P s) q Y

theorem minor_volume (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (ha : q₁.1.1 ∈ Icc 0 T) (hu : ‖q₁.2‖ ≤ R)
    (left : q₁ ∉ commonSites P K R d D p F) (y : Y ∈ pieces D) :
    (velocities R).real (minorSet P K R d D p F q₁ Y) ≤
      (slowCost P D + F.card)*p^(0.000025:ℝ) := by
  rw [add_mul]
  refine (measureReal_union_le _ _).trans
    (add_le_add (slow_volume P dn pp pu R q₁.1 Y) ((measureReal_biUnion_finset_le F _).trans ?_))
  have a (s : ℝ) (hs : s ∈ F) :
      (velocities R).real (candidates P K R d D p (window P s) q₁ Y) ≤ p^(0.000025:ℝ) :=
    le_of_not_ge fun x => left (mem_iUnion₂.mpr ⟨s,hs,ha,hu,Y,y,x⟩)
  exact (Finset.sum_le_sum a).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem reduce_hit (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (f : Icc 0 T ⊆ ⋃ s ∈ F, window P s)
    (ha : a ∈ Icc 0 T) (hu : ‖(P.move 0 a z).2‖ ≤ R) (hv : ‖v‖ ≤ R)
    (ht : t ∈ Icc 0 T ∩ I) (y : Approx P D p Y I)
    (hit : (t,v) ∈ close P K (site P z a).1 Y.2 d p) :
    v ∈ minorSet P K R d D p F (site P z a) Y ∨ (a,v) ∈ Rank.major P Y R p I z := by
  let q := site P z a
  by_cases e : ‖jump P q.1 v Y.1 t‖ ≤ p^(0.001:ℝ)
  · exact Or.inl (Or.inl (slow_at dn pp pu ha ht y hit.2.2 e))
  have j := le_of_not_ge e
  rcases Rank.flat_or_big p (blockB P a t (q.1.2,v))
    (blockA P a t (q.1.2,v) (q.2-v)) _ j with b|b|⟨i,b⟩
  · obtain ⟨s,w,r⟩ := mem_iUnion₂.mp (f ht.1)
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s,w,t,⟨ht.1,r⟩,hv,hit,y.near t ht.2,j,b⟩))
  · exact Or.inr (mem_iUnion.mpr ⟨none,t,ht,ha,hu,hv,hit.2.2,b⟩)
  exact Or.inr (mem_iUnion.mpr ⟨some i,t,ht,ha,hu,hv,hit.2.2,b⟩)

end Exceptional
end
end CoulombR12
