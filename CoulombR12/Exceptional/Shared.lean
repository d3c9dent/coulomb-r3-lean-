import CoulombR12.Exceptional.Overlap

/-! (exception:smallu) over all one-piece targets simultaneously. -/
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


theorem shared_one (P : Density T) (h : 0 ≤ T) (R d : ℝ) (dn : 0 ≤ D) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ d/2 →
    ∀ K : Set PhasePoint, IsClosed K → ∀ J : Set ℝ, IsClosed J → Short P J →
      SharedBound P K R d D p (packConstant R) (contenders P K R d D p J) := by
  obtain ⟨L,lim⟩ := limits_exist P R D
  have ln := (growth_pos _).le.trans lim.flow
  have tiny := small_u R (overlapCost L) (overlapCost_nn ln)
  filter_upwards [tiny,aligned L ln,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with p b al hp pu hd K k J j sh l hl
  have pp : 0 < p := hp
  have pu : p < 1 := pu
  let U := Prod.mk l ⁻¹' contenders P K R d D p J
  have i (u : U) : ∃ Y ∈ pieces D, p^(0.000025:ℝ) ≤
      (velocities R).real (candidates P K R d D p J (l,u.val) Y) := u.property.2.2
  choose Y y m using i
  let S (u : U) := candidates P K R d D p J (l,u.val) (Y u)
  refine b U S ?_ m ?_
  · intro u
    exact (candidates_closed P h k R d D p j (continuous_const (y:=(l,u.val)))
      (continuous_const (y:=Y u)) continuous_id).measurableSet
  intro u v e
  exact overlap lim al dn k.measurableSet u.property.1 sh pp pu.le hd (y u) (y v)
    u.property.2.1 v.property.2.1 (middle_low hl) e (Subset.refl _)

def window (P : Density T) (s : ℝ) := closedBall s (Local.localTime P.M/2)
theorem window_short (P : Density T) (s : ℝ) : Short P (window P s) := by
  intro a ha b hb
  rw [←Real.dist_eq]
  exact (dist_triangle_right b a s).trans
    ((add_le_add (mem_closedBall.mp hb) (mem_closedBall.mp ha)).trans_eq (add_halves _))

lemma windows (P : Density T) :
    ∃ F : Finset ℝ, Icc 0 T ⊆ ⋃ x ∈ F, window P x := by
  let J := fun x : ℝ => ball x (Local.localTime P.M/2)
  have h : Icc 0 T ⊆ ⋃ x, J x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (Local.localTime_pos P.m_nonneg))⟩
  obtain ⟨F,f⟩ := isCompact_Icc.elim_finite_subcover J (fun _ => isOpen_ball) h
  exact ⟨F,f.trans (iUnion₂_mono fun _ _ => ball_subset_closedBall)⟩

def commonSites (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (F : Finset ℝ) :=
  ⋃ s ∈ F, contenders P K R d D p (window P s)

theorem common_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d p : ℝ)
    (dn : 0 ≤ D) (F : Finset ℝ) : IsClosed (commonSites P K R d D p F) :=
  F.finite_toSet.isClosed_biUnion (fun _ _ => contenders_closed P h k _ _ _ dn isClosed_closedBall)

theorem shared_all (P : Density T) (h : 0 ≤ T) (R d : ℝ) (dn : 0 ≤ D) (F : Finset ℝ) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ d/2 → ∀ K : Set PhasePoint, IsClosed K →
      SharedBound P K R d D p (F.card * packConstant R) (commonSites P K R d D p F) := by
  filter_upwards [shared_one P h R d dn] with p b hd K k l hl
  have a (x : ℝ) := b hd K k _ isClosed_closedBall (window_short P x) l hl
  unfold commonSites
  simp only [preimage_iUnion]
  refine ⟨(measure_biUnion_lt_top F.finite_toSet (fun x _ => (a x).1.lt_top)).ne,?_⟩
  refine (measureReal_biUnion_finset_le F _).trans ((Finset.sum_le_sum
    (fun x _ => (a x).2)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

end Exceptional
end
end CoulombR12
