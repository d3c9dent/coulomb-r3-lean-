import CoulombR12.Exceptional.Rank.Event
import CoulombR12.Exceptional.Rank.Slicing

/-! The one-dimensional sections for the launch and velocity directions. -/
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

def shifted (P : Density T) (z : PhasePoint) (a : ℝ) (w : R3) :=
  (P.move 0 a z).2 + w

lemma shifted_norm (u w : R3) (a : ‖u‖ ≤ R) (b : ‖u+w‖ ≤ R) : ‖w‖ ≤ 2*R := by
  have x := norm_sub_le_norm_add w u
  rw [add_comm] at x
  linarith

lemma date_residual (dn : 0 ≤ D) (pp : 0 < p) (hY : Approx P D p Y I)
    (hs : s ∈ Icc 0 T ∩ I) (ht : t ∈ Icc 0 T ∩ I)
    (i : test P Y R p none (site P z a) (shifted P z a w) s)
    (j : test P Y R p none (site P z b) (shifted P z b w) t) :
    ‖(t-s) • jump P (site P z a).1 (shifted P z a w) Y.1 s +
      (b-a) • column P (site P z a) (shifted P z a w) s none‖ ≤
      remainder (factor P R D) p |t-s| |b-a| := by
  have e : ‖w‖ ≤ 2*R := shifted_norm (P.move 0 a z).2 w i.2.1 i.2.2.1
  have k := date_change P (a:=a) (b:=b) i.1 j.1 z (e.trans (by linarith : 2*R ≤ 2*R+1))
  have f : ((a-b) • w,(0:R3)) = (b-a) • ((-w,0) : PhasePoint) := by
    simp [smul_neg,←neg_smul]
  rw [f,abs_sub_comm a b] at k
  have v : ‖((-w,0) : PhasePoint)‖ ≤ 2*R+1 := by simp [Prod.norm_def];linarith
  have y := hit_taylor dn pp hY (a:=a) (b:=b) i.1 j.1 hs ht v
    (le_max_left _ _ : comparable P R D ≤ factor P R D) k i.2.2.2.1 j.2.2.2.1
  rw [column,show (site P z a).2 - shifted P z a w = -w by unfold site shifted; simp]
  exact y

lemma velocity_residual (dn : 0 ≤ D) (pp : 0 < p) (hY : Approx P D p Y I)
    (hs : s ∈ Icc 0 T ∩ I) (ht : t ∈ Icc 0 T ∩ I) {m : Fin 3} {q : Site}
    (i : test P Y R p (some m) q (v+a • axis m) s)
    (j : test P Y R p (some m) q (v+b • axis m) t) :
    ‖(t-s) • jump P q.1 (v+a • axis m) Y.1 s +
      (b-a) • column P q (v+a • axis m) s (some m)‖ ≤
      remainder (factor P R D) p |t-s| |b-a| := by
  have rn := (norm_nonneg _).trans i.2.1
  have v₁ : ‖((0,axis m) : PhasePoint)‖ ≤ 2*R+1 := by simp [Prod.norm_def];linarith
  have e : dist (P.move q.1.1 q.1.1 (q.1.2,v+b • axis m))
      ((q.1.2,v+a • axis m) + (b-a) • ((0,axis m) : PhasePoint)) ≤
        drift P (2*R+1) * |b-a|^2 := by
    rw [P.move_self i.1,show (q.1.2,v+a • axis m) + (b-a) • ((0,axis m) : PhasePoint) =
      (q.1.2,v+b • axis m) by simp [sub_smul,add_assoc],dist_self]
    exact mul_nonneg (drift_nn P (by positivity)) (sq_nonneg _)
  exact hit_taylor dn pp hY i.1 j.1 hs ht v₁ (le_max_left _ _) e i.2.2.2.1 j.2.2.2.1

lemma line_date (tn : 0 ≤ T) (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (ac : Accurate p (factor P R D)) (hY : Approx P D p Y I) (z : PhasePoint) (w : R3) :
    (times T).real {a | (a, shifted P z a w) ∈ event P Y R p I none z} ≤
      lineCost T T * p^(0.105:ℝ) := by
  let H (a s : ℝ) := s ∈ Icc 0 T ∩ I ∧ test P Y R p none (site P z a) (shifted P z a w) s
  have h := large_projection tn tn pp pu ac (H:=H)
    (U:={a | (a, shifted P z a w) ∈ event P Y R p I none z})
    (by
      rintro a ⟨s,hs,i⟩
      exact ⟨test_time i.1,s,test_time hs.1,hs,i⟩)
    (by
      rintro a s ⟨hs,i⟩
      obtain ⟨u,v⟩ := test_bound i hs.1 hY.bounds
      exact ⟨_,_,i.2.2.2.2,u,v,fun b t j => date_residual dn pp hY hs j.1 i j.2⟩)
  exact (real_time_mono h.1 _).trans h.2

lemma line_velocity (tn : 0 ≤ T) (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (ac : Accurate p (factor P R D)) (hY : Approx P D p Y I) (m : Fin 3)
    (z : PhasePoint) (a : ℝ) (v : R3) :
    (times 1).real {b | (a,v+b • axis m) ∈ event P Y R p I (some m) z} ≤
      lineCost 1 T * p^(0.105:ℝ) := by
  let H (b s : ℝ) := s ∈ Icc 0 T ∩ I ∧
    test P Y R p (some m) (site P z a) (v+b • axis m) s
  let U := {b : ℝ | (a,v+b • axis m) ∈ event P Y R p I (some m) z} ∩ Icc 0 1
  have h := large_projection zero_le_one tn pp pu ac (H:=H) (U:=U)
    (by
      rintro b ⟨⟨s,hs,i⟩,hb⟩
      exact ⟨test_time hb,s,test_time hs.1,hs,i⟩)
    (by
      rintro b s ⟨hs,i⟩
      obtain ⟨u,w⟩ := test_bound i hs.1 hY.bounds
      exact ⟨_,_,i.2.2.2.2,u,w,fun c t j => velocity_residual dn pp hY hs j.1 i j.2⟩)
  rw [times,measureReal_def,Measure.restrict_apply' measurableSet_Icc]
  exact h.2

end Rank
end Exceptional
end
end CoulombR12
