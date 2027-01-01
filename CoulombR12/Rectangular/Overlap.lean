import CoulombR12.Rectangular.Pairing

/-! Overlap for two different candidate velocities at a single launch site. -/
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

theorem intersection (lim : Limits P R D L) (al : ∀ w w', PairComparison p L w w' → p^(0.36:ℝ) ≤ ‖w-w'‖ →
      ∃ t : ℝ, ‖w + t • (w-w')‖ ≤ p^(0.01:ℝ))
    (fieldBound : P.M ≤ L) (small : 4*cap P R D*p^(0.43:ℝ) ≤ p^(0.42:ℝ)) (dn : 0 ≤ D)
    (m : MeasurableSet K) (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (hd : p ≤ d/2)
    (y : Y ∈ pieces D) (y' : Y' ∈ pieces D) (a : ‖u₁‖ ≤ R) (b : ‖u₂‖ ≤ R)
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ))
    (sep : p^(0.36:ℝ) ≤ dist u₁ u₂)
    (sub : S₀ ⊆ hits P K R d D p J (l,u₁) Y ∩ hits P K R d D p J (l,u₂) Y') :
    (velocities R).real S₀ ≤ overlapCost L * p^(0.01:ℝ) := by
  have ln := (growth_pos _).le.trans lim.flow
  have vc := unitBallVolumeR3_nonneg
  have pe := Real.rpow_pos_of_pos hp (0.01:ℝ)
  have pu := Real.rpow_le_one hp.le hu (by norm_num : (0:ℝ) ≤ 0.01)
  rcases S₀.eq_empty_or_nonempty with h|⟨v,hv⟩
  · rw [h,measureReal_empty]
    exact mul_nonneg (overlapCost_nn ln) pe.le
  obtain ⟨⟨s,hs,i⟩,⟨s',hs',i'⟩⟩ := sub hv
  let I := Icc (s-p^(0.04:ℝ)) (s+p^(0.04:ℝ))
  by_cases e : S₀ ⊆ contacts P K l Y.2 d p I
  · exact (spread_short (curves_trace dn y.2) m ha hp hu hd e low).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) pe.le)
  obtain ⟨w,mw,miss⟩ := not_subset.mp e
  obtain ⟨⟨t,ht,j⟩,⟨t',ht',j'⟩⟩ := sub mw
  have wide : p^(0.04:ℝ) ≤ |t-s| := by
    by_contra! r
    obtain ⟨u,v⟩ := abs_lt.mp r
    exact miss ⟨t,ht.1,⟨by linarith,by linarith⟩,j.2.1⟩
  have matched (r : ℝ) := near_phase (u:=r) hj hp hs ht (targets ha hs hs' hj hp hu dn y' i i')
    (targets ha ht ht' hj hp hu dn y' j j') wide
  rw [dist_eq_norm] at sep
  have sp := (Real.rpow_pos_of_pos hp (0.36:ℝ)).trans_le sep
  have tube (v : R3) (hv : v ∈ S₀) : ‖u₁-v‖ ≤ L ∧
      ∃ x : ℝ, ‖u₁-v + x • (u₁-u₂)‖ ≤ p^(0.01:ℝ) := by
    obtain ⟨⟨r,hr,i⟩,⟨r',hr',i'⟩⟩ := sub hv
    have data := match_points lim ha hr hr' hj hp hu fieldBound small y y' a b i i' (matched r hr.1)
    have h := al _ _ data
    rw [sub_sub_sub_cancel_right] at h
    exact ⟨data.length,h sep⟩
  refine (tube_volume pe pu ln (norm_pos_iff.mp sp) tube).trans ?_
  exact mul_le_mul (le_add_of_nonneg_left (by norm_num))
    (pow_le_of_le_one pe.le pu (by decide)) (by positivity) (overlapCost_nn ln)

end
end CoulombR12.Rectangular
