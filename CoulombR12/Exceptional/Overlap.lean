import CoulombR12.Exceptional.Match

/-! The two alternatives in (exception:overlap). Either all first times
lie in a short interval, or two of them recover the same comparison phases
at every time. The common velocities then lie near one fixed line. -/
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


def Aligned (p L : ℝ) : Prop :=
  ∀ w w', Comparison p L w w' → p^(0.36:ℝ) ≤ ‖w-w'‖ →
    ∃ t : ℝ, ‖w + t • (w-w')‖ ≤ p^(0.01:ℝ)

def overlapCost (L : ℝ) := 5 + (L+2)*8*unitBallVolumeR3
lemma overlapCost_nn (ln : 0 ≤ L) : 0 ≤ overlapCost L := by
  have := unitBallVolumeR3_nonneg
  unfold overlapCost
  positivity

theorem overlap (lim : Limits P R D L) (al : Aligned p L) (dn : 0 ≤ D)
    (m : MeasurableSet K) (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (hd : p ≤ d/2)
    (y : Y ∈ pieces D) (y' : Y' ∈ pieces D) (a : ‖u₁‖ ≤ R) (b : ‖u₂‖ ≤ R)
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ))
    (sep : p^(0.36:ℝ) ≤ dist u₁ u₂)
    (sub : S ⊆ candidates P K R d D p J (l,u₁) Y ∩ candidates P K R d D p J (l,u₂) Y') :
    (velocities R).real S ≤ overlapCost L * p^(0.01:ℝ) := by
  have ln := (growth_pos _).le.trans lim.flow
  have vc := unitBallVolumeR3_nonneg
  have pe := Real.rpow_pos_of_pos hp (0.01:ℝ)
  have pu := Real.rpow_le_one hp.le hu (by norm_num : (0:ℝ) ≤ 0.01)
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · rw [h,measureReal_empty]
    exact mul_nonneg (overlapCost_nn ln) pe.le
  obtain ⟨⟨s,hs,i⟩,⟨s',hs',i'⟩⟩ := sub hv
  let I := Icc (s-p^(0.04:ℝ)) (s+p^(0.04:ℝ))
  by_cases e : S ⊆ contacts P K l Y.2 d p I
  · exact (spread_short (curves_trace dn y.2) m ha hp hu hd e low).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) pe.le)
  obtain ⟨w,mw,miss⟩ := not_subset.mp e
  obtain ⟨⟨t,ht,j⟩,⟨t',ht',j'⟩⟩ := sub mw
  have wide : p^(0.04:ℝ) ≤ |t-s| := by
    by_contra! r
    obtain ⟨u,v⟩ := abs_lt.mp r
    exact miss ⟨t,ht.1,⟨by linarith,by linarith⟩,j.2.1⟩
  have matched (r : ℝ) := near_phase (u:=r) hj hp hs ht (near_Y ha hs hs' hj hp hu dn y' i i')
    (near_Y ha ht ht' hj hp hu dn y' j j') wide
  rw [dist_eq_norm] at sep
  have sp := (Real.rpow_pos_of_pos hp (0.36:ℝ)).trans_le sep
  have tube (v : R3) (hv : v ∈ S) : ‖u₁-v‖ ≤ L ∧
      ∃ x : ℝ, ‖u₁-v + x • (u₁-u₂)‖ ≤ p^(0.01:ℝ) := by
    obtain ⟨⟨r,hr,i⟩,⟨r',hr',i'⟩⟩ := sub hv
    have data := match_data lim ha hr hr' hj hp hu y' a b i i' (matched r hr.1)
    have h := al _ _ data
    rw [sub_sub_sub_cancel_right] at h
    exact ⟨data.length,h sep⟩
  refine (tube_volume pe pu ln (norm_pos_iff.mp sp) tube).trans ?_
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num))
    (pow_le_of_le_one pe.le pu (by decide)) (by positivity) (overlapCost_nn ln)

end Exceptional
end
end CoulombR12
